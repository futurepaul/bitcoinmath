module

public import TruncMul4MC8.Rigidity

/-!
# Exact Unrestricted Lower Bounds `MC(TruncMul₄) = MC(CycMul₄) = 8`

Proves `8 ≤ C.mcSize` for every unrestricted Boolean XOR–AND circuit computing
`truncMul4` (`𝔽₂[t]/(t⁴)`) or `cycMul4` (`𝔽₂[x]/(x⁴ + 1)`):
1. Redundant gate elimination (`circuit_elim_redundant_gate`), lower-bound increment
   outside a 2D dual span (`circuit_collapse_outside_span2`), and multi-variable
   nonlinear subspace elimination (`circuit_elim_subspace`, generalizing Lemma 1 of
   Yuki Obuchi's `F2MM₂ = 7` proof).
2. All 3 `a₁`-type hyperplane orbits (`MC ≥ 7`) and `a₁ ∩ a₃` codim-2 subspaces (`MC ≥ 6`).
3. 4×4 Pfaffian rank-4 certifier (`pf4_eq_one_imp_rank_ge_4`), analytic Pfaffian
   hyperplane obstruction (`a2_pf4_linear_eq`, `a2_rk2_mask_hyperplane`,
   `a2_no_4_rk2_span`, incorporating Astra-6.3's analytic simplification), zero-slack
   4-AND impossibility on `𝔽₂⁵` (`no_4and_a2_subproblem`), all 4 `a₂`-orbits (`MC ≥ 7`),
   and `a₂ ∩ a₃` codim-2 subspaces (`MC ≥ 6`).
4. Unit-and-swap subgroup `Aut(TruncMul₄)` (order 128) constructive 12-orbit
   normalization (`trunc4_orbit_normalize`), universal `𝔽₂⁵` Cond-A parity obstruction
   (`ker5_no_condA`, `not_qmc5_of_condA`), and all 5 `a₃`-orbits (`MC ≥ 7`).
5. Closing `MC(TruncMul₄) = qMC(TruncMul₄) = 8` and transferring to `CycMul₄` via
   the involutive linear coordinate change `truncToCyc` (`truncMul4_eq_cycMul4_comp`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruncMul4MC8

open scoped BigOperators Matrix

/-! ## Section 1: General Circuit Tools — Redundant Gate Elimination, Gate-1/2 Collapse, and Linear-Subspace Substitution -/

/-- Drop gate `t₀` from an `MCAffine (n + (g + 1))` by replacing wire `n + t₀` with `r : MCAffine (n + t₀.val)`
(an affine combination of inputs and strictly earlier gates `< t₀`). -/
def MCAffine.elimGateAt {n g : ℕ} (a : MCAffine (n + (g + 1))) (t₀ : Fin (g + 1))
    (r : MCAffine (n + t₀.val)) : MCAffine (n + g) where
  const := a.const + a.mask (Fin.natAdd n t₀) * r.const
  mask idx :=
    let c := a.mask (Fin.natAdd n t₀)
    Fin.addCases
      (fun i : Fin n =>
        a.mask (Fin.castAdd (g + 1) i) + c * r.mask (Fin.castAdd t₀.val i))
      (fun u : Fin g =>
        a.mask (Fin.natAdd n (t₀.succAbove u)) +
        if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0)
      idx

lemma MCAffine.elimGateAt_eval {n g : ℕ} (a : MCAffine (n + (g + 1))) (t₀ : Fin (g + 1))
    (r : MCAffine (n + t₀.val))
    (w : Fin (n + (g + 1)) → ZMod 2) (w' : Fin (n + g) → ZMod 2)
    (hin : ∀ i : Fin n, w' (Fin.castAdd g i) = w (Fin.castAdd (g + 1) i))
    (hgate : ∀ u : Fin g, w' (Fin.natAdd n u) = w (Fin.natAdd n (t₀.succAbove u)))
    (hr : w (Fin.natAdd n t₀) =
      r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * w (Fin.castAdd (g + 1) i)) +
        ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) * w (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩)) :
    (a.elimGateAt t₀ r).eval w' = a.eval w := by
  simp only [MCAffine.eval, MCAffine.elimGateAt]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  set c := a.mask (Fin.natAdd n t₀)
  have hsum_in :
      (∑ i : Fin n, (a.mask (Fin.castAdd (g + 1) i) + c * r.mask (Fin.castAdd t₀.val i)) *
        w' (Fin.castAdd g i)) =
      (∑ i : Fin n, a.mask (Fin.castAdd (g + 1) i) * w (Fin.castAdd (g + 1) i)) +
      c * ∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * w (Fin.castAdd (g + 1) i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hin i]; ring
  have hsum_g1 :
      (∑ u : Fin g, (a.mask (Fin.natAdd n (t₀.succAbove u)) +
        if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
        w' (Fin.natAdd n u)) =
      (∑ u : Fin g, a.mask (Fin.natAdd n (t₀.succAbove u)) * w (Fin.natAdd n (t₀.succAbove u))) +
      c * ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
        w (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
    have hsplit :
        (∑ u : Fin g, (a.mask (Fin.natAdd n (t₀.succAbove u)) +
          if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u)) =
        (∑ u : Fin g, a.mask (Fin.natAdd n (t₀.succAbove u)) * w' (Fin.natAdd n u)) +
        ∑ u : Fin g, (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => by rw [hgate u]
    · rw [Finset.mul_sum]
      have h1 : (∑ u : Fin g, (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u)) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin g => u.val < t₀.val),
            (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
              w' (Fin.natAdd n u) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [h1]
      refine Finset.sum_bij
        (fun u hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin t₀.val))
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ _ u₂ _ h => Fin.ext (congr_arg (@Fin.val t₀.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩)
        (fun u hu => ?_)
      have hu' : u.val < t₀.val := (Finset.mem_filter.mp hu).2
      have hlt : u.castSucc < t₀ := hu'
      have hsa : t₀.succAbove u = ⟨u.val, Nat.lt_trans hu' t₀.isLt⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; ext; rfl
      simp only [hu', ↓reduceDIte, hgate, hsa]; ring
  have hsum_full :
      (∑ u : Fin (g + 1), a.mask (Fin.natAdd n u) * w (Fin.natAdd n u)) =
      c * w (Fin.natAdd n t₀) +
      ∑ u : Fin g, a.mask (Fin.natAdd n (t₀.succAbove u)) * w (Fin.natAdd n (t₀.succAbove u)) := by
    rw [Fin.sum_univ_succAbove _ t₀]
  rw [hsum_in, hsum_g1, hsum_full, hr]
  ring

/-- Eliminate gate `t₀` from `P : MCProgram n (g + 1)` given its affine expression `r : MCAffine (n + t₀.val)`. -/
def MCProgram.elimGateAt {n : ℕ} :
    ∀ {g : ℕ} (t₀ : Fin (g + 1)), MCAffine (n + t₀.val) → MCProgram n (g + 1) → MCProgram n g
  | 0, _, _, .gate _ _ => .empty
  | _ + 1, t₀, r, .gate prev line =>
      Fin.lastCases
        (fun _ => prev)
        (fun u (r' : MCAffine (n + u.castSucc.val)) =>
          .gate (prev.elimGateAt u r') ⟨line.lhs.elimGateAt u r', line.rhs.elimGateAt u r'⟩)
        t₀ r

lemma MCProgram.elimGateAt_allWires {n : ℕ} :
    ∀ {g : ℕ} (t₀ : Fin (g + 1)) (r : MCAffine (n + t₀.val)) (P : MCProgram n (g + 1)) (x : Vec n),
      (P.allWires x (Fin.natAdd n t₀) =
        r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * x i) +
          ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
            P.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩)) →
      ∀ u : Fin g,
        (P.elimGateAt t₀ r).allWires x (Fin.natAdd n u) = P.allWires x (Fin.natAdd n (t₀.succAbove u))
  | 0, _, _, .gate _ _, _, _, u => Fin.elim0 u
  | g + 1, t₀, r, .gate prev line, x, hr, u => by
      refine Fin.lastCases (motive := fun t₀ => ∀ (r : MCAffine (n + t₀.val)),
        (MCProgram.gate prev line).allWires x (Fin.natAdd n t₀) =
          r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * x i) +
            ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
              (MCProgram.gate prev line).allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) →
        ∀ u : Fin (g + 1),
          ((MCProgram.gate prev line).elimGateAt t₀ r).allWires x (Fin.natAdd n u) =
            (MCProgram.gate prev line).allWires x (Fin.natAdd n (t₀.succAbove u))) ?_ ?_ t₀ r hr u
      · intro r _ u
        simp only [MCProgram.elimGateAt, Fin.lastCases_last, Fin.succAbove_last]
        have hc : Fin.natAdd n u.castSucc = (Fin.natAdd n u).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]
      · intro t' r hr u
        simp only [MCProgram.elimGateAt, Fin.lastCases_castSucc]
        have hr_prev : prev.allWires x (Fin.natAdd n t') =
            r.const + (∑ i : Fin n, r.mask (Fin.castAdd t'.val i) * x i) +
              ∑ j : Fin t'.val, r.mask (Fin.natAdd n j) *
                prev.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩) := by
          have hc1 : Fin.natAdd n t'.castSucc = (Fin.natAdd n t').castSucc := by ext; simp
          rw [hc1, MCProgram.allWires_castSucc] at hr
          refine hr.trans ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hc2 : Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt t'.castSucc.isLt⟩ : Fin (g + 2)) =
              (Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩ : Fin (g + 1))).castSucc := by
            ext; simp
          rw [hc2, MCProgram.allWires_castSucc]
        have ih := prev.elimGateAt_allWires t' r x hr_prev
        refine Fin.lastCases ?_ ?_ u
        · have h1 : Fin.natAdd n (Fin.last g) = Fin.last (n + g) := by ext; simp
          have h2 : Fin.natAdd n (t'.castSucc.succAbove (Fin.last g)) = Fin.last (n + (g + 1)) := by
            have hsa : t'.castSucc.succAbove (Fin.last g) = Fin.last (g + 1) := by
              rw [Fin.succAbove_of_le_castSucc]
              · ext; simp
              · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last t')
            rw [hsa]; ext; simp
          simp only [MCProgram.allWires]
          rw [h1, h2]
          refine (Fin.snoc_last _ _).trans ?_
          symm
          refine (Fin.snoc_last (α := fun _ => ZMod 2) _ _).trans ?_
          symm
          have hr_eval : prev.allWires x (Fin.natAdd n t') =
              r.const + (∑ i : Fin n, r.mask (Fin.castAdd t'.val i) * prev.allWires x (Fin.castAdd (g + 1) i)) +
                ∑ j : Fin t'.val, r.mask (Fin.natAdd n j) *
                  prev.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩) := by
            refine hr_prev.trans ?_
            congr 1; congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd]
          have hL := line.lhs.elimGateAt_eval t' r (prev.allWires x) ((prev.elimGateAt t' r).allWires x)
            (fun i => by rw [prev.allWires_castAdd, (prev.elimGateAt t' r).allWires_castAdd])
            ih hr_eval
          have hR := line.rhs.elimGateAt_eval t' r (prev.allWires x) ((prev.elimGateAt t' r).allWires x)
            (fun i => by rw [prev.allWires_castAdd, (prev.elimGateAt t' r).allWires_castAdd])
            ih hr_eval
          rw [hL, hR]
        · intro v
          have hc1 : Fin.natAdd n v.castSucc = (Fin.natAdd n v).castSucc := by ext; simp
          have hsa : t'.castSucc.succAbove v.castSucc = (t'.succAbove v).castSucc := by
            by_cases h : v.castSucc < t'
            · rw [Fin.succAbove_of_castSucc_lt _ _ h,
                Fin.succAbove_of_castSucc_lt _ _ (show v.castSucc.castSucc < t'.castSucc from h)]
            · push Not at h
              rw [Fin.succAbove_of_le_castSucc _ _ h,
                Fin.succAbove_of_le_castSucc _ _ (show t'.castSucc ≤ v.castSucc.castSucc from h)]
              rfl
          have hc2 : Fin.natAdd n (t'.castSucc.succAbove v.castSucc) =
              (Fin.natAdd n (t'.succAbove v)).castSucc := by rw [hsa]; ext; simp
          rw [hc1, hc2, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc]
          exact ih v

/-- If gate `t₀` of an `MCCircuit` lies in `wireSpan C.program t₀.val`, it can be eliminated to produce
an equivalent circuit with `mcSize - 1` gates! -/
theorem circuit_elim_redundant_gate {n m k : ℕ} {F : Fin m → BFun n}
    (C : MCCircuit n m) (hsz : C.mcSize = k + 1) (hC : C.computes F)
    (t₀ : Fin (k + 1)) (hred : (hsz ▸ C.program).gateFun t₀ ∈ wireSpan (hsz ▸ C.program) t₀.val) :
    ∃ C' : MCCircuit n m, C'.mcSize = k ∧ C'.computes F := by
  rcases C with ⟨g, P, out⟩
  dsimp only at hsz hC hred
  subst hsz
  rw [wireSpan, Submodule.mem_sup] at hred
  rcases hred with ⟨f_aff, hf_aff, f_g, hf_g, hsum⟩
  rcases hf_aff with ⟨c₀, u₀, hu₀⟩
  have hset_eq : {f : BFun n | ∃ i : Fin (k + 1), i.val < t₀.val ∧ f = P.gateFun i} =
      Set.range (fun j : Fin t₀.val => P.gateFun ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
    ext f; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩, j.isLt, rfl⟩
  rw [hset_eq, Submodule.mem_span_range_iff_exists_fun] at hf_g
  rcases hf_g with ⟨coeff, hcoeff⟩
  let r : MCAffine (n + t₀.val) := ⟨c₀, Fin.addCases u₀ coeff⟩
  have hr : ∀ x : Vec n, P.allWires x (Fin.natAdd n t₀) =
      r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * x i) +
        ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
          P.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
    intro x
    have hx := congr_fun hsum x
    simp only [Pi.add_apply, hu₀ x, ← hcoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, MCProgram.gateFun] at hx
    simpa [r, Fin.addCases_left, Fin.addCases_right, add_assoc] using hx.symm
  refine ⟨⟨k, P.elimGateAt t₀ r, fun j => (out j).elimGateAt t₀ r⟩, rfl, fun x j => ?_⟩
  rw [← hC x j]
  refine (out j).elimGateAt_eval t₀ r (P.allWires x) ((P.elimGateAt t₀ r).allWires x)
    (fun i => by rw [P.allWires_castAdd, (P.elimGateAt t₀ r).allWires_castAdd])
    (P.elimGateAt_allWires t₀ r x (hr x)) ?_
  refine (hr x).trans ?_
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ => by rw [P.allWires_castAdd]

/-- Helper: given any nonzero `w : Vec (n + 1)` and `d : ZMod 2`, construct an affine hyperplane embedding
`x₀ + ι(Vec n)` whose image is `{x | d + w ⬝ᵥ x = 0}` with `Function.Injective ι`. -/
lemma exists_hyperplane_embedding {n : ℕ} (d : ZMod 2) {w : Vec (n + 1)} (hw : w ≠ 0) :
    ∃ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)),
      Function.Injective ι ∧
      (∀ y : Vec n, dotProduct w (ι y) = 0) ∧
      (∀ y : Vec n, d + dotProduct w (x₀ + ι y) = 0) := by
  have hex_i : ∃ i₀ : Fin (n + 1), w i₀ = 1 := by
    by_contra h; push Not at h; apply hw; ext i
    rcases zmod2_eq_zero_or_one (w i) with h0 | h1
    · exact h0
    · exact (h i h1).elim
  rcases hex_i with ⟨i₀, hi₀⟩
  let x₀ : Vec (n + 1) := d • Pi.single i₀ 1
  let ι : Vec n →ₗ[ZMod 2] Vec (n + 1) :=
    { toFun := fun y => i₀.insertNth (∑ j : Fin n, w (i₀.succAbove j) * y j) y
      map_add' := fun y₁ y₂ => by
        ext i; refine Fin.succAboveCases i₀ ?_ ?_ i
        · simp only [Fin.insertNth_apply_same, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        · intro j; simp [Fin.insertNth_apply_succAbove]
      map_smul' := fun c y => by
        ext i; refine Fin.succAboveCases i₀ ?_ ?_ i
        · simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · intro j; simp [Fin.insertNth_apply_succAbove] }
  have hinj : Function.Injective ι := fun y₁ y₂ h => by
    ext j; have hj := congr_fun h (i₀.succAbove j); simpa [ι, Fin.insertNth_apply_succAbove] using hj
  have hι : ∀ y : Vec n, dotProduct w (ι y) = 0 := fun y => by
    unfold dotProduct
    rw [Fin.sum_univ_succAbove _ i₀]
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, hi₀, one_mul]
    exact zmod2_add_self _
  refine ⟨x₀, ι, hinj, hι, fun y => ?_⟩
  rw [dotProduct_add, hι y, add_zero]
  have hx0 : dotProduct w x₀ = d := by simp [dotProduct, x₀, Pi.single_apply, hi₀]
  rw [hx0, zmod2_add_self]

lemma isAffine_comp_affine {n n' : ℕ} (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n')
    {f : BFun n'} (hf : IsAffine f) : IsAffine (fun y => f (x₀ + ι y)) := by
  rcases hf with ⟨c, u, hu⟩
  refine ⟨c + dotProduct u x₀, fun j => dotProduct u (ι (Pi.single j 1)), fun y => ?_⟩
  dsimp only
  rw [hu (x₀ + ι y), dotProduct_add, ← add_assoc]
  congr 1
  conv_lhs => rw [vec_eq_sum_single y]
  rw [map_sum]
  simp_rw [map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Algebraic helper in `𝔽₂`: for any two vectors `u, v`, any `w₁, w₂ ∈ span {u, v}` satisfy
`(w₁ · x)(w₂ · x) = γ (u · x)(v · x) + affine`. -/
lemma span2_mul_eq_uv {n : ℕ} (u v w₁ w₂ : Vec n)
    (hw₁ : w₁ ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec n)))
    (hw₂ : w₂ ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec n))) :
    ∃ (γ : ZMod 2) (m : BFun n), IsAffine m ∧
      ∀ x : Vec n, dotProduct w₁ x * dotProduct w₂ x = γ * (dotProduct u x * dotProduct v x) + m x := by
  rw [Submodule.mem_span_pair] at hw₁ hw₂
  rcases hw₁ with ⟨a₁, b₁, rfl⟩
  rcases hw₂ with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * b₂ + b₁ * a₂, fun x => (a₁ * a₂) * dotProduct u x + (b₁ * b₂) * dotProduct v x, ?_, fun x => ?_⟩
  · refine ⟨0, (a₁ * a₂) • u + (b₁ * b₂) • v, fun x => ?_⟩
    simp only [zero_add, add_dotProduct, smul_dotProduct, smul_eq_mul]
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hsq : ∀ z : ZMod 2, z * z = z := zmod2_mul_self
    calc (a₁ * (u ⬝ᵥ x) + b₁ * (v ⬝ᵥ x)) * (a₂ * (u ⬝ᵥ x) + b₂ * (v ⬝ᵥ x))
        = (a₁ * b₂ + b₁ * a₂) * (u ⬝ᵥ x * v ⬝ᵥ x) +
          (a₁ * a₂) * (u ⬝ᵥ x * u ⬝ᵥ x) + (b₁ * b₂) * (v ⬝ᵥ x * v ⬝ᵥ x) := by ring
      _ = (a₁ * b₂ + b₁ * a₂) * (u ⬝ᵥ x * v ⬝ᵥ x) +
          ((a₁ * a₂) * (u ⬝ᵥ x) + (b₁ * b₂) * (v ⬝ᵥ x)) := by rw [hsq, hsq]; ring

/-- Algebraic helper in `𝔽₂`: for any `w ∈ span {u, v}`, `(u · x)(v · x)(w · x) = γ (u · x)(v · x)`. -/
lemma span2_uv_mul_eq {n : ℕ} (u v w : Vec n)
    (hw : w ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec n))) :
    ∃ γ : ZMod 2, ∀ x : Vec n, (dotProduct u x * dotProduct v x) * dotProduct w x =
      γ * (dotProduct u x * dotProduct v x) := by
  rw [Submodule.mem_span_pair] at hw
  rcases hw with ⟨a, b, rfl⟩
  refine ⟨a + b, fun x => ?_⟩
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hsq : ∀ z : ZMod 2, z * z = z := zmod2_mul_self
  calc (u ⬝ᵥ x * v ⬝ᵥ x) * (a * (u ⬝ᵥ x) + b * (v ⬝ᵥ x))
      = a * ((u ⬝ᵥ x * u ⬝ᵥ x) * v ⬝ᵥ x) + b * (u ⬝ᵥ x * (v ⬝ᵥ x * v ⬝ᵥ x)) := by ring
    _ = (a + b) * (u ⬝ᵥ x * v ⬝ᵥ x) := by rw [hsq, hsq]; ring

/-- **Universal Gate-1 + Gate-2 Collapse Theorem (`circuit_collapse_outside_span2`):**
Let `u, v : Vec (n + 1)` and `k ≥ 2`. Suppose:
1. Every circuit computing `F` has `mcSize ≥ k`, AND
2. For EVERY nonzero `w ∉ span {u, v}` and every injective affine hyperplane embedding `(x₀, ι)`
   orthogonal to `w`, every circuit computing `F ∘ (x₀ + ι ·)` has `mcSize ≥ k`.
Then EVERY circuit computing `F` has `mcSize ≥ k + 1`! -/
theorem circuit_collapse_outside_span2 {n m k : ℕ} {F : Fin m → BFun (n + 1)}
    (hk : 2 ≤ k) (u v : Vec (n + 1))
    (hfull : ∀ C : MCCircuit (n + 1) m, C.computes F → k ≤ C.mcSize)
    (hH : ∀ (w : Vec (n + 1)), w ≠ 0 → w ∉ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) →
      ∀ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)),
        Function.Injective ι → (∀ y, dotProduct w (ι y) = 0) →
        ∀ C' : MCCircuit n m, C'.computes (fun j y => F j (x₀ + ι y)) → k ≤ C'.mcSize)
    (C : MCCircuit (n + 1) m) (hC : C.computes F) : k + 1 ≤ C.mcSize := by
  by_contra hlt
  have hge := hfull C hC
  have hsz : C.mcSize = k := by omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rcases C with ⟨g, P, out⟩
  dsimp only at hsz hC
  subst hsz
  -- Helper 1: No gate t₀ can be redundant on all of Vec (n + 1)!
  have no_red_full : ∀ t₀ : Fin (k' + 2), P.gateFun t₀ ∉ wireSpan P t₀.val := by
    intro t₀ hred
    rcases circuit_elim_redundant_gate ⟨k' + 2, P, out⟩ rfl hC t₀ hred with ⟨C', hC'sz, hC'comp⟩
    have := hfull C' hC'comp; omega
  -- Helper 2: If d + w · x = 0 forces gate t₀ into wireSpan (P.substAffine x₀ ι) t₀.val, then w ∈ span {u, v}!
  have must_in_span2 : ∀ (d : ZMod 2) (w : Vec (n + 1)) (t₀ : Fin (k' + 2)),
      (∀ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)),
        (∀ y, d + dotProduct w (x₀ + ι y) = 0) →
        (P.substAffine x₀ ι).gateFun t₀ ∈ wireSpan (P.substAffine x₀ ι) t₀.val) →
      w ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
    intro d w t₀ hkill
    by_contra hnot
    have hw_ne : w ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    rcases exists_hyperplane_embedding d hw_ne with ⟨x₀, ι, hinj, hι, hzero⟩
    let C₁ : MCCircuit n m := (⟨k' + 2, P, out⟩ : MCCircuit (n + 1) m).substAffine x₀ ι
    have hC₁comp := MCCircuit.substAffine_computes x₀ ι ⟨k' + 2, P, out⟩ hC
    rcases circuit_elim_redundant_gate C₁ rfl hC₁comp t₀ (hkill x₀ ι hzero) with ⟨C', hC'sz, hC'comp⟩
    have := hH w hw_ne hnot x₀ ι hinj hι C' hC'comp
    omega
  -- Helper 3: Restricting a gateFun via substAffine!
  have hgate_subst : ∀ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)) (t : Fin (k' + 2)) (y : Vec n),
      (P.substAffine x₀ ι).gateFun t y = P.gateFun t (x₀ + ι y) := fun x₀ ι t y => by
    exact P.substAffine_allWires_gate x₀ ι y t
  -- Helper 4: wireSpan 0 = affineSubmodule!
  have hws0 : wireSpan P 0 = affineSubmodule (n + 1) := by
    dsimp only [wireSpan]
    have hemp : {f : BFun (n + 1) | ∃ i : Fin (k' + 2), i.val < 0 ∧ f = P.gateFun i} = ∅ := by ext f; simp
    rw [hemp, Submodule.span_empty, sup_bot_eq]
  have hws0' : ∀ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)),
      wireSpan (P.substAffine x₀ ι) 0 = affineSubmodule n := fun x₀ ι => by
    dsimp only [wireSpan]
    have hemp : {f : BFun n | ∃ i : Fin (k' + 2), i.val < 0 ∧ f = (P.substAffine x₀ ι).gateFun i} = ∅ := by
      ext f; simp
    rw [hemp, Submodule.span_empty, sup_bot_eq]
  -- Helper 5: wireSpan 1 = D ⊔ span {gateFun 0}!
  have hmem_ws1 : ∀ {k'' : ℕ} (Q : MCProgram k'' (k' + 2)) (γ : ZMod 2) (m : BFun k''),
      IsAffine m → (γ • Q.gateFun 0 + m) ∈ wireSpan Q 1 := by
    intro k'' Q γ m hm
    rw [add_comm (γ • Q.gateFun 0) m]
    refine Submodule.add_mem _ (Submodule.mem_sup_left hm)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)))
  -- GATE 0: g₀ = L₀ * R₀!
  have hL0 : IsAffine (P.gateLhs 0) := by
    have hm := gateLhs_mem_wireSpan P 0; change P.gateLhs 0 ∈ wireSpan P 0 at hm; rwa [hws0] at hm
  have hR0 : IsAffine (P.gateRhs 0) := by
    have hm := gateRhs_mem_wireSpan P 0; change P.gateRhs 0 ∈ wireSpan P 0 at hm; rwa [hws0] at hm
  rcases hL0 with ⟨d₁, w₁, hw₁⟩
  rcases hR0 with ⟨d₂, w₂, hw₂⟩
  have hw₁_mem : w₁ ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
    refine must_in_span2 d₁ w₁ 0 fun x₀ ι hzero => ?_
    change (P.substAffine x₀ ι).gateFun 0 ∈ wireSpan (P.substAffine x₀ ι) 0
    rw [hws0']
    have h0 : (P.substAffine x₀ ι).gateFun 0 = 0 := by
      ext y; rw [hgate_subst, P.gateFun_eq_mul, Pi.mul_apply, hw₁, hzero y, zero_mul]; rfl
    rw [h0]; exact isAffine_const 0
  have hw₂_mem : w₂ ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
    refine must_in_span2 d₂ w₂ 0 fun x₀ ι hzero => ?_
    change (P.substAffine x₀ ι).gateFun 0 ∈ wireSpan (P.substAffine x₀ ι) 0
    rw [hws0']
    have h0 : (P.substAffine x₀ ι).gateFun 0 = 0 := by
      ext y; rw [hgate_subst, P.gateFun_eq_mul, Pi.mul_apply, hw₂, hzero y, mul_zero]; rfl
    rw [h0]; exact isAffine_const 0
  -- Hence g₀ = (u · x)(v · x) + m₀ for some affine m₀!
  rcases span2_mul_eq_uv u v w₁ w₂ hw₁_mem hw₂_mem with ⟨γ₀, m₀', hm₀', hmul0⟩
  have hg0_eq : ∃ m₀ : BFun (n + 1), IsAffine m₀ ∧
      ∀ x : Vec (n + 1), P.gateFun 0 x = γ₀ * (dotProduct u x * dotProduct v x) + m₀ x := by
    let m₀ : BFun (n + 1) := fun x => m₀' x + (d₁ * d₂ + d₁ * dotProduct w₂ x + d₂ * dotProduct w₁ x)
    have hm₀ : IsAffine m₀ := by
      refine isAffine_add hm₀' ⟨d₁ * d₂, d₁ • w₂ + d₂ • w₁, fun x => ?_⟩
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    refine ⟨m₀, hm₀, fun x => ?_⟩
    rw [P.gateFun_eq_mul, Pi.mul_apply, hw₁, hw₂]
    have hm := hmul0 x
    dsimp only [m₀]
    calc (d₁ + w₁ ⬝ᵥ x) * (d₂ + w₂ ⬝ᵥ x)
        = (w₁ ⬝ᵥ x * w₂ ⬝ᵥ x) + (d₁ * d₂ + d₁ * (w₂ ⬝ᵥ x) + d₂ * (w₁ ⬝ᵥ x)) := by ring
      _ = γ₀ * (u ⬝ᵥ x * v ⬝ᵥ x) + (m₀' x + (d₁ * d₂ + d₁ * (w₂ ⬝ᵥ x) + d₂ * (w₁ ⬝ᵥ x))) := by
          rw [hm]; ring
  rcases hg0_eq with ⟨m₀, hm₀, hg0⟩
  have hγ₀_one : γ₀ = 1 := by
    rcases zmod2_eq_zero_or_one γ₀ with rfl | rfl
    · exfalso; apply no_red_full 0; change P.gateFun 0 ∈ wireSpan P 0; rw [hws0]
      have : P.gateFun 0 = m₀ := funext fun x => by simp [hg0 x]
      rwa [this]
    · rfl
  subst hγ₀_one
  simp only [one_mul] at hg0
  -- GATE 1: P₁, Q₁ ∈ wireSpan P 1 = D ⊔ span {g₀}!
  have hws1_decomp : ∀ f : BFun (n + 1), f ∈ wireSpan P 1 →
      ∃ (α : ZMod 2) (L : BFun (n + 1)), IsAffine L ∧ f = α • P.gateFun 0 + L := by
    intro f hf
    rw [wireSpan, Submodule.mem_sup] at hf
    rcases hf with ⟨L, hL, g', hg', rfl⟩
    have hset : {f : BFun (n + 1) | ∃ i : Fin (k' + 2), i.val < 1 ∧ f = P.gateFun i} = {P.gateFun 0} := by
      ext h; constructor
      · rintro ⟨i, hi, rfl⟩
        have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
        simp [hi0]
      · rintro rfl; exact ⟨0, by simp, rfl⟩
    rw [hset, Submodule.mem_span_singleton] at hg'
    rcases hg' with ⟨α, rfl⟩
    exact ⟨α, L, hL, add_comm _ _⟩
  have hP1_mem : P.gateLhs 1 ∈ wireSpan P 1 := gateLhs_mem_wireSpan P 1
  have hQ1_mem : P.gateRhs 1 ∈ wireSpan P 1 := gateRhs_mem_wireSpan P 1
  rcases hws1_decomp _ hP1_mem with ⟨α, L₁, hL₁, hP1⟩
  rcases hws1_decomp _ hQ1_mem with ⟨β, R₁, hR₁, hQ1⟩
  -- Helper: given affine A, B such that g₁ = A * B + γ • g₀ + m_aff (with IsAffine m_aff), contradiction!
  have kill_aff_prod : ∀ (A B m_aff : BFun (n + 1)) (γ : ZMod 2),
      IsAffine A → IsAffine B → IsAffine m_aff →
      (∀ x, P.gateFun 1 x = γ * P.gateFun 0 x + m_aff x + A x * B x) → False := by
    intro A B m_aff γ hA hB hm_aff hform
    rcases hA with ⟨cA, wA, hwA⟩
    rcases hB with ⟨cB, wB, hwB⟩
    have hwA_mem : wA ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
      refine must_in_span2 cA wA 1 fun x₀ ι hzero => ?_
      have heq : (P.substAffine x₀ ι).gateFun 1 =
          γ • (P.substAffine x₀ ι).gateFun 0 + (fun y => m_aff (x₀ + ι y)) := by
        ext y
        rw [hgate_subst, hform, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgate_subst, hwA, hzero y, zero_mul, add_zero]
      rw [heq]
      exact hmem_ws1 (P.substAffine x₀ ι) γ _ (isAffine_comp_affine x₀ ι hm_aff)
    have hwB_mem : wB ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
      refine must_in_span2 cB wB 1 fun x₀ ι hzero => ?_
      have heq : (P.substAffine x₀ ι).gateFun 1 =
          γ • (P.substAffine x₀ ι).gateFun 0 + (fun y => m_aff (x₀ + ι y)) := by
        ext y
        rw [hgate_subst, hform, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgate_subst, hwB, hzero y, mul_zero, add_zero]
      rw [heq]
      exact hmem_ws1 (P.substAffine x₀ ι) γ _ (isAffine_comp_affine x₀ ι hm_aff)
    -- Both wA, wB ∈ span {u, v} ⇒ A * B ∈ D ⊔ span {g₀} ⇒ g₁ ∈ wireSpan P 1, contradiction!
    rcases span2_mul_eq_uv u v wA wB hwA_mem hwB_mem with ⟨δ, mAB', hmAB', hAB⟩
    apply no_red_full 1
    let m_tot : BFun (n + 1) := fun x =>
      m_aff x + δ * m₀ x + mAB' x + (cA * cB + cA * dotProduct wB x + cB * dotProduct wA x)
    have hm_tot : IsAffine m_tot := by
      refine isAffine_add (isAffine_add (isAffine_add hm_aff (isAffine_smul δ hm₀)) hmAB')
        ⟨cA * cB, cA • wB + cB • wA, fun x => ?_⟩
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    have heq : P.gateFun 1 = (γ + δ) • P.gateFun 0 + m_tot := by
      ext x
      rw [hform x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwA x, hwB x]
      have h1 := hAB x
      have h2 := hg0 x
      have h2m : P.gateFun 0 x + m₀ x = dotProduct u x * dotProduct v x := by
        rw [h2, add_assoc, zmod2_add_self, add_zero]
      dsimp only [m_tot]
      calc γ * P.gateFun 0 x + m_aff x + (cA + wA ⬝ᵥ x) * (cB + wB ⬝ᵥ x)
          = γ * P.gateFun 0 x + m_aff x + (wA ⬝ᵥ x * wB ⬝ᵥ x) +
            (cA * cB + cA * (wB ⬝ᵥ x) + cB * (wA ⬝ᵥ x)) := by ring
        _ = γ * P.gateFun 0 x + m_aff x + (δ * (u ⬝ᵥ x * v ⬝ᵥ x) + mAB' x) +
            (cA * cB + cA * (wB ⬝ᵥ x) + cB * (wA ⬝ᵥ x)) := by rw [h1]
        _ = γ * P.gateFun 0 x + m_aff x + (δ * (P.gateFun 0 x + m₀ x) + mAB' x) +
            (cA * cB + cA * (wB ⬝ᵥ x) + cB * (wA ⬝ᵥ x)) := by rw [← h2m]
        _ = (γ + δ) * P.gateFun 0 x +
            (m_aff x + δ * m₀ x + mAB' x + (cA * cB + cA * (wB ⬝ᵥ x) + cB * (wA ⬝ᵥ x))) := by ring
    rw [heq]
    exact hmem_ws1 P (γ + δ) m_tot hm_tot
  -- Helper: given affine P_aff, Q_aff such that g₁ = (g₀ + P_aff) * Q_aff, contradiction!
  have kill_g0_prod : ∀ (P_aff Q_aff : BFun (n + 1)), IsAffine P_aff → IsAffine Q_aff →
      (∀ x, P.gateFun 1 x = (P.gateFun 0 x + P_aff x) * Q_aff x) → False := by
    intro P_aff Q_aff hPa hQa hform
    rcases hQa with ⟨cQ, wQ, hwQ⟩
    have hwQ_mem : wQ ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
      refine must_in_span2 cQ wQ 1 fun x₀ ι hzero => ?_
      have h0 : (P.substAffine x₀ ι).gateFun 1 = (0 : ZMod 2) • (P.substAffine x₀ ι).gateFun 0 + 0 := by
        ext y
        rw [hgate_subst, hform, hwQ, hzero y, mul_zero]; simp
      rw [h0]
      exact hmem_ws1 (P.substAffine x₀ ι) 0 0 (isAffine_const 0)
    rcases span2_uv_mul_eq u v wQ hwQ_mem with ⟨δ, hδ⟩
    let γ : ZMod 2 := cQ + δ
    refine kill_aff_prod (m₀ + P_aff) Q_aff (γ • m₀) γ
      (isAffine_add hm₀ hPa) ⟨cQ, wQ, hwQ⟩ (isAffine_smul γ hm₀) fun x => ?_
    rw [hform x, hg0 x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmulQ : (u ⬝ᵥ x * v ⬝ᵥ x) * Q_aff x = γ * (u ⬝ᵥ x * v ⬝ᵥ x) := by
      rw [hwQ x]
      calc (u ⬝ᵥ x * v ⬝ᵥ x) * (cQ + wQ ⬝ᵥ x)
          = cQ * (u ⬝ᵥ x * v ⬝ᵥ x) + (u ⬝ᵥ x * v ⬝ᵥ x) * (wQ ⬝ᵥ x) := by ring
        _ = (cQ + δ) * (u ⬝ᵥ x * v ⬝ᵥ x) := by rw [hδ x]; ring
    calc (u ⬝ᵥ x * v ⬝ᵥ x + m₀ x + P_aff x) * Q_aff x
        = (u ⬝ᵥ x * v ⬝ᵥ x) * Q_aff x + (m₀ x + P_aff x) * Q_aff x := by ring
      _ = γ * (u ⬝ᵥ x * v ⬝ᵥ x) + (m₀ x + P_aff x) * Q_aff x := by rw [hmulQ]
      _ = γ * (u ⬝ᵥ x * v ⬝ᵥ x + m₀ x) + γ * m₀ x + (m₀ x + P_aff x) * Q_aff x := by
          have hz : γ * m₀ x + γ * m₀ x = 0 := zmod2_add_self _
          calc γ * (u ⬝ᵥ x * v ⬝ᵥ x) + (m₀ x + P_aff x) * Q_aff x
              = γ * (u ⬝ᵥ x * v ⬝ᵥ x) + (γ * m₀ x + γ * m₀ x) + (m₀ x + P_aff x) * Q_aff x := by
                rw [hz, add_zero]
            _ = _ := by ring
  -- Now split on (α, β) ∈ (ZMod 2)²!
  rcases zmod2_eq_zero_or_one α with rfl | rfl <;> rcases zmod2_eq_zero_or_one β with rfl | rfl
  · refine kill_aff_prod L₁ R₁ 0 0 hL₁ hR₁ (isAffine_const 0) fun x => ?_
    rw [P.gateFun_eq_mul, Pi.mul_apply, hP1, hQ1]; simp
  · refine kill_g0_prod R₁ L₁ hR₁ hL₁ fun x => ?_
    rw [P.gateFun_eq_mul, Pi.mul_apply, hP1, hQ1]; simp [mul_comm]
  · refine kill_g0_prod L₁ R₁ hL₁ hR₁ fun x => ?_
    rw [P.gateFun_eq_mul, Pi.mul_apply, hP1, hQ1]; simp
  · refine kill_g0_prod L₁ (fun x => 1 + L₁ x + R₁ x) hL₁
      (isAffine_add (isAffine_add (isAffine_const 1) hL₁) hR₁) fun x => ?_
    rw [P.gateFun_eq_mul, Pi.mul_apply, hP1, hQ1]
    simp only [Pi.add_apply, one_smul]
    have key : ∀ a b c : ZMod 2, (a + b) * (a + c) = (a + b) * (1 + b + c) := by decide
    exact key (P.gateFun 0 x) (L₁ x) (R₁ x)

/-! ### General Nonlinear Gate-Elimination Substitution Theorem (`circuit_elim_one_var` & `circuit_elim_subspace`) -/

/-- Substitute the last input wire `Fin.last n` with `0` in an `MCAffine ((n + 1) + g)` (used for gates `< t₀`). -/
def MCAffine.killLastInput {n g : ℕ} (a : MCAffine ((n + 1) + g)) : MCAffine (n + g) where
  const := a.const
  mask idx := Fin.addCases
    (fun i : Fin n => a.mask (Fin.castAdd g i.castSucc))
    (fun u : Fin g => a.mask (Fin.natAdd (n + 1) u))
    idx

lemma MCAffine.killLastInput_eval {n g : ℕ} (a : MCAffine ((n + 1) + g))
    (w : Fin ((n + 1) + g) → ZMod 2) (w' : Fin (n + g) → ZMod 2)
    (hin : ∀ i : Fin n, w' (Fin.castAdd g i) = w (Fin.castAdd g i.castSucc))
    (hlast : w (Fin.castAdd g (Fin.last n)) = 0)
    (hgate : ∀ u : Fin g, w' (Fin.natAdd n u) = w (Fin.natAdd (n + 1) u)) :
    a.killLastInput.eval w' = a.eval w := by
  simp only [MCAffine.eval, MCAffine.killLastInput]
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_castSucc (n := n)]
  simp only [Fin.addCases_left, Fin.addCases_right, hlast, mul_zero, add_zero]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun i _ => by rw [hin i]
  · refine Finset.sum_congr rfl fun u _ => by rw [hgate u]

/-- Simultaneously substitute the last input wire `Fin.last n` by `r : MCAffine (n + t₀.val)` AND drop gate `t₀`
(which evaluates to `0` under this substitution)! -/
def MCAffine.substLastAndDrop {n g : ℕ} (a : MCAffine ((n + 1) + (g + 1))) (t₀ : Fin (g + 1))
    (r : MCAffine (n + t₀.val)) : MCAffine (n + g) where
  const := a.const + a.mask (Fin.castAdd (g + 1) (Fin.last n)) * r.const
  mask idx :=
    let c := a.mask (Fin.castAdd (g + 1) (Fin.last n))
    Fin.addCases
      (fun i : Fin n =>
        a.mask (Fin.castAdd (g + 1) i.castSucc) + c * r.mask (Fin.castAdd t₀.val i))
      (fun u : Fin g =>
        a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) +
        if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0)
      idx

lemma MCAffine.substLastAndDrop_eval {n g : ℕ} (a : MCAffine ((n + 1) + (g + 1))) (t₀ : Fin (g + 1))
    (r : MCAffine (n + t₀.val))
    (w : Fin ((n + 1) + (g + 1)) → ZMod 2) (w' : Fin (n + g) → ZMod 2)
    (hin : ∀ i : Fin n, w' (Fin.castAdd g i) = w (Fin.castAdd (g + 1) i.castSucc))
    (hgate : ∀ u : Fin g, w' (Fin.natAdd n u) = w (Fin.natAdd (n + 1) (t₀.succAbove u)))
    (hgt0 : w (Fin.natAdd (n + 1) t₀) = 0)
    (hlast : w (Fin.castAdd (g + 1) (Fin.last n)) =
      r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * w (Fin.castAdd (g + 1) i.castSucc)) +
        ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
          w (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩)) :
    (a.substLastAndDrop t₀ r).eval w' = a.eval w := by
  simp only [MCAffine.eval, MCAffine.substLastAndDrop]
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_castSucc (n := n)]
  simp only [Fin.addCases_left, Fin.addCases_right]
  set c := a.mask (Fin.castAdd (g + 1) (Fin.last n))
  have hsum_in :
      (∑ i : Fin n, (a.mask (Fin.castAdd (g + 1) i.castSucc) + c * r.mask (Fin.castAdd t₀.val i)) *
        w' (Fin.castAdd g i)) =
      (∑ i : Fin n, a.mask (Fin.castAdd (g + 1) i.castSucc) * w (Fin.castAdd (g + 1) i.castSucc)) +
      c * ∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * w (Fin.castAdd (g + 1) i.castSucc) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hin i]; ring
  have hsum_g1 :
      (∑ u : Fin g, (a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) +
        if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
        w' (Fin.natAdd n u)) =
      (∑ u : Fin g, a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) * w (Fin.natAdd (n + 1) (t₀.succAbove u))) +
      c * ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
        w (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
    have hsplit :
        (∑ u : Fin g, (a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) +
          if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u)) =
        (∑ u : Fin g, a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) * w' (Fin.natAdd n u)) +
        ∑ u : Fin g, (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => by rw [hgate u]
    · rw [Finset.mul_sum]
      have h1 : (∑ u : Fin g, (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u)) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin g => u.val < t₀.val),
            (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
              w' (Fin.natAdd n u) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [h1]
      refine Finset.sum_bij
        (fun u hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin t₀.val))
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ _ u₂ _ h => Fin.ext (congr_arg (@Fin.val t₀.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩)
        (fun u hu => ?_)
      have hu' : u.val < t₀.val := (Finset.mem_filter.mp hu).2
      have hlt : u.castSucc < t₀ := hu'
      have hsa : t₀.succAbove u = ⟨u.val, Nat.lt_trans hu' t₀.isLt⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; ext; rfl
      simp only [hu', ↓reduceDIte, hgate, hsa]; ring
  have hsum_full :
      (∑ u : Fin (g + 1), a.mask (Fin.natAdd (n + 1) u) * w (Fin.natAdd (n + 1) u)) =
      ∑ u : Fin g, a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) * w (Fin.natAdd (n + 1) (t₀.succAbove u)) := by
    rw [Fin.sum_univ_succAbove _ t₀, hgt0, mul_zero, zero_add]
  rw [hsum_in, hsum_g1, hsum_full, hlast]
  ring

/-- Set the last input wire `Fin.last n` to `0` across an entire `MCProgram (n + 1) g`. -/
def MCProgram.killLastInput {n : ℕ} : ∀ {g : ℕ}, MCProgram (n + 1) g → MCProgram n g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate prev.killLastInput ⟨line.lhs.killLastInput, line.rhs.killLastInput⟩

lemma MCProgram.killLastInput_allWires {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram (n + 1) g) (x : Vec n) (u : Fin g),
      P.killLastInput.allWires x (Fin.natAdd n u) = P.allWires (Fin.snoc x 0) (Fin.natAdd (n + 1) u)
  | 0, .empty, _, u => Fin.elim0 u
  | g + 1, .gate prev line, x, u => by
      refine Fin.lastCases ?_ ?_ u
      · simp only [MCProgram.killLastInput, MCProgram.allWires]
        have h1 : Fin.natAdd n (Fin.last g) = Fin.last (n + g) := by ext; simp
        have h2 : Fin.natAdd (n + 1) (Fin.last g) = Fin.last ((n + 1) + g) := by ext; simp
        rw [h1, h2]
        refine (Fin.snoc_last _ _).trans ?_
        symm
        refine (Fin.snoc_last (α := fun _ => ZMod 2) _ _).trans ?_
        symm
        have hin : ∀ i : Fin n, prev.killLastInput.allWires x (Fin.castAdd g i) =
            prev.allWires (Fin.snoc x 0) (Fin.castAdd g i.castSucc) := fun i => by
          rw [prev.killLastInput.allWires_castAdd, prev.allWires_castAdd, Fin.snoc_castSucc]
        have hlast : prev.allWires (Fin.snoc x 0) (Fin.castAdd g (Fin.last n)) = 0 := by
          rw [prev.allWires_castAdd, Fin.snoc_last]
        have hL := line.lhs.killLastInput_eval (prev.allWires (Fin.snoc x 0)) (prev.killLastInput.allWires x)
          hin hlast (prev.killLastInput_allWires x)
        have hR := line.rhs.killLastInput_eval (prev.allWires (Fin.snoc x 0)) (prev.killLastInput.allWires x)
          hin hlast (prev.killLastInput_allWires x)
        rw [hL, hR]
      · intro v
        have hc1 : Fin.natAdd n v.castSucc = (Fin.natAdd n v).castSucc := by ext; simp
        have hc2 : Fin.natAdd (n + 1) v.castSucc = (Fin.natAdd (n + 1) v).castSucc := by ext; simp
        simp only [MCProgram.killLastInput]
        rw [hc1, hc2, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc]
        exact prev.killLastInput_allWires x v

/-- Simultaneously eliminate gate `t₀` and substitute `Fin.last n := r` on all gates `> t₀`. -/
def MCProgram.substLastAndDrop {n : ℕ} :
    ∀ {g : ℕ} (t₀ : Fin (g + 1)), MCAffine (n + t₀.val) → MCProgram (n + 1) (g + 1) → MCProgram n g
  | 0, _, _, .gate _ _ => .empty
  | _ + 1, t₀, r, .gate prev line =>
      Fin.lastCases
        (fun _ => prev.killLastInput)
        (fun u (r' : MCAffine (n + u.castSucc.val)) =>
          .gate (prev.substLastAndDrop u r') ⟨line.lhs.substLastAndDrop u r', line.rhs.substLastAndDrop u r'⟩)
        t₀ r

lemma MCProgram.substLastAndDrop_allWires {n : ℕ} :
    ∀ {g : ℕ} (t₀ : Fin (g + 1)) (r : MCAffine (n + t₀.val)) (P : MCProgram (n + 1) (g + 1))
      (x : Vec n) (z : ZMod 2),
      (∀ s : Fin (g + 1), s.val < t₀.val →
        P.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) s) =
        P.allWires (Fin.snoc x 0) (Fin.natAdd (n + 1) s)) →
      P.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) t₀) = 0 →
      z = r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * x i) +
          ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
            P.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) →
      ∀ u : Fin g,
        (P.substLastAndDrop t₀ r).allWires x (Fin.natAdd n u) =
        P.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) (t₀.succAbove u))
  | 0, _, _, .gate _ _, _, _, _, _, _, u => Fin.elim0 u
  | g + 1, t₀, r, .gate prev line, x, z, hindep, hgt0, hz, u => by
      refine Fin.lastCases (motive := fun t₀ => ∀ (r : MCAffine (n + t₀.val)),
        (∀ s : Fin (g + 2), s.val < t₀.val →
          (MCProgram.gate prev line).allWires (Fin.snoc x z) (Fin.natAdd (n + 1) s) =
          (MCProgram.gate prev line).allWires (Fin.snoc x 0) (Fin.natAdd (n + 1) s)) →
        (MCProgram.gate prev line).allWires (Fin.snoc x z) (Fin.natAdd (n + 1) t₀) = 0 →
        z = r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * x i) +
            ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
              (MCProgram.gate prev line).allWires (Fin.snoc x z)
                (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) →
        ∀ u : Fin (g + 1),
          ((MCProgram.gate prev line).substLastAndDrop t₀ r).allWires x (Fin.natAdd n u) =
          (MCProgram.gate prev line).allWires (Fin.snoc x z) (Fin.natAdd (n + 1) (t₀.succAbove u)))
        ?_ ?_ t₀ r hindep hgt0 hz u
      · intro r hindep _ _ u
        simp only [MCProgram.substLastAndDrop, Fin.lastCases_last, Fin.succAbove_last]
        rw [prev.killLastInput_allWires x u]
        have hc : Fin.natAdd (n + 1) u.castSucc = (Fin.natAdd (n + 1) u).castSucc := by ext; simp
        have hs := hindep u.castSucc u.isLt
        rw [hc, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc] at hs
        rw [hc, MCProgram.allWires_castSucc, hs]
      · intro t' r hindep hgt0 hz u
        simp only [MCProgram.substLastAndDrop, Fin.lastCases_castSucc]
        have hindep_prev : ∀ s : Fin (g + 1), s.val < t'.val →
            prev.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) s) =
            prev.allWires (Fin.snoc x 0) (Fin.natAdd (n + 1) s) := by
          intro s hs
          have h := hindep s.castSucc hs
          have hc : Fin.natAdd (n + 1) s.castSucc = (Fin.natAdd (n + 1) s).castSucc := by ext; simp
          rwa [hc, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc] at h
        have hgt0_prev : prev.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) t') = 0 := by
          have hc : Fin.natAdd (n + 1) t'.castSucc = (Fin.natAdd (n + 1) t').castSucc := by ext; simp
          rwa [hc, MCProgram.allWires_castSucc] at hgt0
        have hz_prev : z = r.const + (∑ i : Fin n, r.mask (Fin.castAdd t'.val i) * x i) +
            ∑ j : Fin t'.val, r.mask (Fin.natAdd n j) *
              prev.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩) := by
          refine hz.trans ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hc : Fin.natAdd (n + 1) (⟨j.val, Nat.lt_trans j.isLt t'.castSucc.isLt⟩ : Fin (g + 2)) =
              (Fin.natAdd (n + 1) (⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩ : Fin (g + 1))).castSucc := by
            ext; simp
          rw [hc, MCProgram.allWires_castSucc]
        have ih := prev.substLastAndDrop_allWires t' r x z hindep_prev hgt0_prev hz_prev
        refine Fin.lastCases ?_ ?_ u
        · have h1 : Fin.natAdd n (Fin.last g) = Fin.last (n + g) := by ext; simp
          have h2 : Fin.natAdd (n + 1) (t'.castSucc.succAbove (Fin.last g)) = Fin.last ((n + 1) + (g + 1)) := by
            have hsa : t'.castSucc.succAbove (Fin.last g) = Fin.last (g + 1) := by
              rw [Fin.succAbove_of_le_castSucc]; · ext; simp
              · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last t')
            rw [hsa]; ext; simp
          simp only [MCProgram.allWires]
          rw [h1, h2]
          refine (Fin.snoc_last _ _).trans ?_
          symm
          refine (Fin.snoc_last (α := fun _ => ZMod 2) _ _).trans ?_
          symm
          have hin : ∀ i : Fin n, (prev.substLastAndDrop t' r).allWires x (Fin.castAdd g i) =
              prev.allWires (Fin.snoc x z) (Fin.castAdd (g + 1) i.castSucc) := fun i => by
            rw [(prev.substLastAndDrop t' r).allWires_castAdd, prev.allWires_castAdd, Fin.snoc_castSucc]
          have hlast : prev.allWires (Fin.snoc x z) (Fin.castAdd (g + 1) (Fin.last n)) =
              r.const + (∑ i : Fin n, r.mask (Fin.castAdd t'.val i) *
                prev.allWires (Fin.snoc x z) (Fin.castAdd (g + 1) i.castSucc)) +
              ∑ j : Fin t'.val, r.mask (Fin.natAdd n j) *
                prev.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩) := by
            rw [prev.allWires_castAdd, Fin.snoc_last]
            refine hz_prev.trans ?_
            congr 1; congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd, Fin.snoc_castSucc]
          have hL := line.lhs.substLastAndDrop_eval t' r (prev.allWires (Fin.snoc x z))
            ((prev.substLastAndDrop t' r).allWires x) hin ih hgt0_prev hlast
          have hR := line.rhs.substLastAndDrop_eval t' r (prev.allWires (Fin.snoc x z))
            ((prev.substLastAndDrop t' r).allWires x) hin ih hgt0_prev hlast
          rw [hL, hR]
        · intro v
          have hc1 : Fin.natAdd n v.castSucc = (Fin.natAdd n v).castSucc := by ext; simp
          have hsa : t'.castSucc.succAbove v.castSucc = (t'.succAbove v).castSucc := by
            by_cases h : v.castSucc < t'
            · rw [Fin.succAbove_of_castSucc_lt _ _ h,
                Fin.succAbove_of_castSucc_lt _ _ (show v.castSucc.castSucc < t'.castSucc from h)]
            · push Not at h
              rw [Fin.succAbove_of_le_castSucc _ _ h,
                Fin.succAbove_of_le_castSucc _ _ (show t'.castSucc ≤ v.castSucc.castSucc from h)]
              rfl
          have hc2 : Fin.natAdd (n + 1) (t'.castSucc.succAbove v.castSucc) =
              (Fin.natAdd (n + 1) (t'.succAbove v)).castSucc := by rw [hsa]; ext; simp
          rw [hc1, hc2, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc]
          exact ih v

/-- Extract the exact `MCAffine ((n + 1) + t.val)` defining gate `t`'s left or right input! -/
def MCProgram.gateLhsAff {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (t : Fin g) → MCAffine (n + t.val)
  | 0, .empty, t => Fin.elim0 t
  | _ + 1, .gate prev line, t =>
      Fin.lastCases line.lhs (fun u => prev.gateLhsAff u) t

def MCProgram.gateRhsAff {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (t : Fin g) → MCAffine (n + t.val)
  | 0, .empty, t => Fin.elim0 t
  | _ + 1, .gate prev line, t =>
      Fin.lastCases line.rhs (fun u => prev.gateRhsAff u) t

lemma MCProgram.gateLhs_eq_aff {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g) (x : Vec n),
      P.gateLhs t x =
        (P.gateLhsAff t).const +
        (∑ i : Fin n, (P.gateLhsAff t).mask (Fin.castAdd t.val i) * x i) +
        ∑ j : Fin t.val, (P.gateLhsAff t).mask (Fin.natAdd n j) *
          P.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩)
  | 0, .empty, t, _ => Fin.elim0 t
  | g + 1, .gate prev line, t, x => by
      refine Fin.lastCases ?_ ?_ t
      · simp only [MCProgram.gateLhs, MCProgram.gateLhsAff, Fin.lastCases_last, Fin.val_last,
          MCAffine.eval, Fin.sum_univ_add, add_assoc]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hc : Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt (Fin.last g).isLt⟩ : Fin (g + 1)) =
              (Fin.natAdd n j).castSucc := by ext; simp
          rw [hc, MCProgram.allWires_castSucc]
      · intro u
        have ih := prev.gateLhs_eq_aff u x
        simp only [MCProgram.gateLhs, MCProgram.gateLhsAff, Fin.lastCases_castSucc, Fin.val_castSucc]
        refine ih.trans ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc : Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt u.castSucc.isLt⟩ : Fin (g + 1)) =
            (Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt u.isLt⟩ : Fin g)).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]

lemma MCProgram.gateRhs_eq_aff {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g) (x : Vec n),
      P.gateRhs t x =
        (P.gateRhsAff t).const +
        (∑ i : Fin n, (P.gateRhsAff t).mask (Fin.castAdd t.val i) * x i) +
        ∑ j : Fin t.val, (P.gateRhsAff t).mask (Fin.natAdd n j) *
          P.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩)
  | 0, .empty, t, _ => Fin.elim0 t
  | g + 1, .gate prev line, t, x => by
      refine Fin.lastCases ?_ ?_ t
      · simp only [MCProgram.gateRhs, MCProgram.gateRhsAff, Fin.lastCases_last, Fin.val_last,
          MCAffine.eval, Fin.sum_univ_add, add_assoc]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hc : Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt (Fin.last g).isLt⟩ : Fin (g + 1)) =
              (Fin.natAdd n j).castSucc := by ext; simp
          rw [hc, MCProgram.allWires_castSucc]
      · intro u
        have ih := prev.gateRhs_eq_aff u x
        simp only [MCProgram.gateRhs, MCProgram.gateRhsAff, Fin.lastCases_castSucc, Fin.val_castSucc]
        refine ih.trans ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc : Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt u.castSucc.isLt⟩ : Fin (g + 1)) =
            (Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt u.isLt⟩ : Fin g)).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]

/-- Substitute a linear map on `Vec (n + (r + 1))` that fixes the first `n` coordinates `x` and applies
`z ↦ s₀.insertNth (z_last + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z'` on the last `r + 1` coordinates. -/
def zShearLin (n r : ℕ) (s₀ : Fin (r + 1)) (l : Vec (r + 1)) :
    Vec ((n + r) + 1) →ₗ[ZMod 2] Vec (n + (r + 1)) where
  toFun v :=
    let x : Vec n := fun i => v (Fin.castAdd r i).castSucc
    let z' : Vec r := fun u => v (Fin.natAdd n u).castSucc
    let zl : ZMod 2 := v (Fin.last (n + r))
    Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (zl + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z')
  map_add' v₁ v₂ := by
    ext i
    refine Fin.addCases (m := n) (n := r + 1) ?_ ?_ i
    · intro a; simp [Fin.append_left]
    · intro b
      simp only [Fin.append_right, Pi.add_apply]
      refine Fin.succAboveCases s₀ ?_ ?_ b
      · simp only [Fin.insertNth_apply_same, mul_add, Finset.sum_add_distrib]; ring
      · intro u; simp [Fin.insertNth_apply_succAbove]
  map_smul' c v := by
    ext i
    refine Fin.addCases (m := n) (n := r + 1) ?_ ?_ i
    · intro a; simp [Fin.append_left]
    · intro b
      simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      refine Fin.succAboveCases s₀ ?_ ?_ b
      · simp only [Fin.insertNth_apply_same]
        rw [mul_add, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun u _ => by ring
      · intro u; simp [Fin.insertNth_apply_succAbove]

/-- Helper: compose an `MCCircuit n m` with any linear map `A : Vec n' →ₗ Vec n` (zero shift!). -/
def MCCircuit.compLinear {n n' m : ℕ} (A : Vec n' →ₗ[ZMod 2] Vec n) (C : MCCircuit n m) : MCCircuit n' m :=
  C.substAffine 0 A

lemma MCCircuit.compLinear_computes {n n' m : ℕ} (A : Vec n' →ₗ[ZMod 2] Vec n)
    (C : MCCircuit n m) {F : Fin m → BFun n} (hC : C.computes F) :
    (C.compLinear A).computes (fun j y => F j (A y)) := by
  simpa [MCCircuit.compLinear] using C.substAffine_computes 0 A hC

/-- **Multi-Variable Linear-Subspace Gate-Elimination Theorem (`circuit_elim_subspace`):**
Suppose `F : Fin m → BFun (n + r)` is linear in the last `r` variables `z : Vec r`:
`F j (Fin.append x z) = F₀ j x + ∑ t : Fin r, z t * T j t x`,
and for every nonzero `v : Vec r`, some output `j₀` has non-constant directional derivative
`x ↦ ∑ t, v t * T j₀ t x`.
Then EVERY unrestricted circuit `C` computing `F` satisfies `r ≤ C.mcSize`, and there exist
`f : Vec n → Vec r` and an unrestricted circuit `C'` of size `C.mcSize - r` computing
`x ↦ F j (Fin.append x (f x))` (a possibly nonlinear graph restriction).
*(Generalizes the nonlinear variable-substitution step in Lemma 1 of Yuki Obuchi's `F2MM₂ = 7` proof
to multi-variable subspace elimination while retaining the substituted outputs.)* -/
theorem circuit_elim_subspace {n m : ℕ} :
    ∀ (r : ℕ) {F : Fin m → BFun (n + r)} (F₀ : Fin m → BFun n) (T : Fin m → Fin r → BFun n),
      (∀ (j : Fin m) (x : Vec n) (z : Vec r),
        F j (Fin.append x z) = F₀ j x + ∑ t : Fin r, z t * T j t x) →
      (∀ v : Vec r, v ≠ 0 → ∃ (j₀ : Fin m) (x₁ x₂ : Vec n),
        (∑ t : Fin r, v t * T j₀ t x₁) ≠ (∑ t : Fin r, v t * T j₀ t x₂)) →
      ∀ (C : MCCircuit (n + r) m), C.computes F →
        r ≤ C.mcSize ∧ ∃ (f : Vec n → Vec r) (C' : MCCircuit n m),
          C'.mcSize = C.mcSize - r ∧ C'.computes (fun j x => F j (Fin.append x (f x)))
  | 0, F, F₀, T, _, _, C, hC => by
      refine ⟨Nat.zero_le _, fun _ => Fin.elim0, C, by simp, fun x j => ?_⟩
      have happ : Fin.append x (Fin.elim0 : Vec 0) = x := by
        ext i
        have hi : i.val < n := i.isLt
        simp only [Fin.append, Fin.addCases, hi, ↓reduceDIte]
        congr 1
      dsimp only
      rw [happ]; exact hC x j
  | r + 1, F, F₀, T, hlin, hinj, C, hC => by
      classical
      rcases C with ⟨k, P, out⟩
      dsimp only at hC ⊢
      -- `dep t`: gate `t` depends on the last `r + 1` variables `z`!
      let dep : Fin k → Prop := fun t => ∃ (x : Vec n) (z : Vec (r + 1)),
        P.gateFun t (Fin.append x z) ≠ P.gateFun t (Fin.append x 0)
      have hex_dep : ∃ t : Fin k, dep t := by
        by_contra hall
        have hall' : ∀ (t : Fin k) (x : Vec n) (z : Vec (r + 1)),
            P.gateFun t (Fin.append x z) = P.gateFun t (Fin.append x 0) := by
          intro t x z; by_contra hne; exact hall ⟨t, x, z, hne⟩
        let e0 : Vec (r + 1) := Pi.single (0 : Fin (r + 1)) (1 : ZMod 2)
        have hv : e0 ≠ 0 := by
          intro h; have := congr_fun h 0; simp [e0] at this
        rcases hinj e0 hv with ⟨j₀, x₁, x₂, hne⟩
        apply hne
        have hdiff : ∀ x : Vec n,
            (∑ t : Fin (r + 1), e0 t * T j₀ t x) =
            (out j₀).mask (Fin.castAdd k (Fin.natAdd n 0)) := by
          intro x
          have h1 := hlin j₀ x e0
          have h0 := hlin j₀ x 0
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
          have hFdiff : F j₀ (Fin.append x e0) + F j₀ (Fin.append x 0) =
              ∑ t : Fin (r + 1), e0 t * T j₀ t x := by
            rw [h1, h0]
            calc F₀ j₀ x + (∑ t, e0 t * T j₀ t x) + F₀ j₀ x
                = (F₀ j₀ x + F₀ j₀ x) + ∑ t, e0 t * T j₀ t x := by ring
              _ = _ := by rw [zmod2_add_self, zero_add]
          rw [← hFdiff, ← hC (Fin.append x e0) j₀, ← hC (Fin.append x 0) j₀]
          simp only [MCCircuit.eval, MCAffine.eval]
          rw [Fin.sum_univ_add (a := n + (r + 1)) (b := k), Fin.sum_univ_add (a := n + (r + 1)) (b := k)]
          have hxin : ∀ (z : Vec (r + 1)),
              (∑ i : Fin (n + (r + 1)), (out j₀).mask (Fin.castAdd k i) *
                P.allWires (Fin.append x z) (Fin.castAdd k i)) =
              (∑ i : Fin n, (out j₀).mask (Fin.castAdd k (Fin.castAdd (r + 1) i)) * x i) +
              (∑ u : Fin (r + 1), (out j₀).mask (Fin.castAdd k (Fin.natAdd n u)) * z u) := by
            intro z
            rw [Fin.sum_univ_add (a := n) (b := r + 1)]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => by rw [P.allWires_castAdd, Fin.append_left]
            · refine Finset.sum_congr rfl fun u _ => by rw [P.allWires_castAdd, Fin.append_right]
          have hgeq : ∀ t : Fin k, P.allWires (Fin.append x e0) (Fin.natAdd (n + (r + 1)) t) =
              P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) t) := fun t => hall' t x e0
          have hze0 : (∑ u : Fin (r + 1), (out j₀).mask (Fin.castAdd k (Fin.natAdd n u)) * e0 u) =
              (out j₀).mask (Fin.castAdd k (Fin.natAdd n 0)) := by
            rw [Fin.sum_univ_succ]
            have h0 : e0 0 = 1 := by simp [e0]
            have hs : ∀ u : Fin r, e0 u.succ = 0 := fun u => by simp [e0]
            simp only [h0, hs, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
          have hz0 : (∑ u : Fin (r + 1), (out j₀).mask (Fin.castAdd k (Fin.natAdd n u)) * (0 : Vec (r + 1)) u) = 0 := by
            simp
          rw [hxin e0, hxin 0, hze0, hz0, add_zero]
          simp_rw [hgeq]
          have hz : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
          set S1 := ∑ i : Fin n, (out j₀).mask (Fin.castAdd k (Fin.castAdd (r + 1) i)) * x i
          set S2 := ∑ t : Fin k, (out j₀).mask (Fin.natAdd (n + (r + 1)) t) *
            P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) t)
          set c := (out j₀).const
          set d := (out j₀).mask (Fin.castAdd k (Fin.natAdd n 0))
          calc c + (S1 + d + S2) + (c + (S1 + S2)) = (c + c) + (S1 + S1) + (S2 + S2) + d := by ring
            _ = d := by rw [hz c, hz S1, hz S2]; ring
        rw [hdiff x₁, hdiff x₂]
      rcases hex_dep with ⟨t_any, ht_any⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := t_any.isLt; omega⟩
      -- Pick the LEAST gate t₀ depending on z!
      let P_nat : ℕ → Prop := fun idx => ∃ h : idx < k' + 1, dep ⟨idx, h⟩
      have hex_nat : ∃ idx, P_nat idx := ⟨t_any.val, t_any.isLt, ht_any⟩
      let idx₀ := Nat.find hex_nat
      have hspec := Nat.find_spec hex_nat
      let t₀ : Fin (k' + 1) := ⟨idx₀, hspec.1⟩
      have ht₀_dep : dep t₀ := hspec.2
      have hbefore : ∀ s : Fin (k' + 1), s.val < t₀.val →
          ∀ (x : Vec n) (z : Vec (r + 1)),
            P.allWires (Fin.append x z) (Fin.natAdd (n + (r + 1)) s) =
            P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) s) := by
        intro s hs x z
        by_contra hne
        exact Nat.find_min hex_nat hs ⟨s.isLt, x, z, hne⟩
      -- Some z-coordinate has mask = 1 in gateLhsAff t₀ or gateRhsAff t₀!
      have hmask_ex : ∃ (s₀ : Fin (r + 1)),
          (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s₀)) = 1 ∨
          (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s₀)) = 1 := by
        by_contra hall
        push Not at hall
        have hL0 : ∀ s : Fin (r + 1), (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s)) = 0 := by
          intro s; rcases zmod2_eq_zero_or_one _ with h | h; exact h; exact ((hall s).1 h).elim
        have hR0 : ∀ s : Fin (r + 1), (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s)) = 0 := by
          intro s; rcases zmod2_eq_zero_or_one _ with h | h; exact h; exact ((hall s).2 h).elim
        rcases ht₀_dep with ⟨x, z, hne⟩
        apply hne
        rw [P.gateFun_eq_mul, Pi.mul_apply, Pi.mul_apply,
          P.gateLhs_eq_aff t₀, P.gateLhs_eq_aff t₀, P.gateRhs_eq_aff t₀, P.gateRhs_eq_aff t₀]
        have hsumL : (∑ i : Fin (n + (r + 1)), (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x z i) =
            ∑ i : Fin (n + (r + 1)), (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x 0 i := by
          rw [Fin.sum_univ_add (a := n) (b := r + 1), Fin.sum_univ_add (a := n) (b := r + 1)]
          simp only [Fin.append_left, Fin.append_right, hL0, zero_mul, Finset.sum_const_zero, add_zero]
        have hsumR : (∑ i : Fin (n + (r + 1)), (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x z i) =
            ∑ i : Fin (n + (r + 1)), (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x 0 i := by
          rw [Fin.sum_univ_add (a := n) (b := r + 1), Fin.sum_univ_add (a := n) (b := r + 1)]
          simp only [Fin.append_left, Fin.append_right, hR0, zero_mul, Finset.sum_const_zero, add_zero]
        have hgeq : ∀ j : Fin t₀.val,
            P.allWires (Fin.append x z) (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) =
            P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) :=
          fun j => hbefore ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩ j.isLt x z
        simp_rw [hsumL, hsumR, hgeq]
      rcases hmask_ex with ⟨s₀, hs₀⟩
      -- Extract the active affine wire `a` of gate `t₀`!
      obtain ⟨a, ha_s₀, ha_kill⟩ :
          ∃ a : MCAffine ((n + (r + 1)) + t₀.val),
            a.mask (Fin.castAdd t₀.val (Fin.natAdd n s₀)) = 1 ∧
            ∀ (x : Vec n) (z : Vec (r + 1)),
              (a.const + (∑ i : Fin (n + (r + 1)), a.mask (Fin.castAdd t₀.val i) * Fin.append x z i) +
                ∑ j : Fin t₀.val, a.mask (Fin.natAdd (n + (r + 1)) j) *
                  P.allWires (Fin.append x z) (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) = 0) →
              P.allWires (Fin.append x z) (Fin.natAdd (n + (r + 1)) t₀) = 0 := by
        rcases hs₀ with hL | hR
        · refine ⟨P.gateLhsAff t₀, hL, fun x z hz => ?_⟩
          change P.gateFun t₀ (Fin.append x z) = 0
          rw [P.gateFun_eq_mul, Pi.mul_apply, P.gateLhs_eq_aff t₀, hz, zero_mul]
        · refine ⟨P.gateRhsAff t₀, hR, fun x z hz => ?_⟩
          change P.gateFun t₀ (Fin.append x z) = 0
          rw [P.gateFun_eq_mul, Pi.mul_apply, P.gateRhs_eq_aff t₀, hz, mul_zero]
      -- Let `l : Vec (r + 1)` be the z-coefficients of `a`, and shear by `A = zShearLin n r s₀ l`!
      let l : Vec (r + 1) := fun s => a.mask (Fin.castAdd t₀.val (Fin.natAdd n s))
      let A : Vec ((n + r) + 1) →ₗ[ZMod 2] Vec (n + (r + 1)) := zShearLin n r s₀ l
      let PA : MCProgram ((n + r) + 1) (k' + 1) := P.substAffine 0 A
      let outA : Fin m → MCAffine (((n + r) + 1) + (k' + 1)) := fun j => (out j).substAffine 0 A
      have hCA_comp : (⟨k' + 1, PA, outA⟩ : MCCircuit ((n + r) + 1) m).computes (fun j v => F j (A v)) := by
        simpa [PA, outA, MCCircuit.substAffine, zero_add] using MCCircuit.substAffine_computes 0 A ⟨k' + 1, P, out⟩ hC
      -- Key fact: A (snoc (append x z') zl) = append x (s₀.insertNth (zl + ∑ u, l (s₀.succAbove u) * z' u) z')!
      have hA_snoc : ∀ (x : Vec n) (z' : Vec r) (zl : ZMod 2),
          A (Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl) =
          Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (zl + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z') := by
        intro x z' zl
        dsimp only [A, zShearLin, LinearMap.coe_mk, AddHom.coe_mk]
        have hx : (fun i : Fin n => Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl (Fin.castAdd r i).castSucc) = x := by
          ext i; rw [Fin.snoc_castSucc, Fin.append_left]
        have hz' : (fun u : Fin r => Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl (Fin.natAdd n u).castSucc) = z' := by
          ext u; rw [Fin.snoc_castSucc, Fin.append_right]
        have hzl : Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl (Fin.last (n + r)) = zl := Fin.snoc_last _ _
        rw [hx, hz', hzl]
        simp_rw [Fin.snoc_castSucc, Fin.append_right]
      -- Build `r_aff : MCAffine ((n + r) + t₀.val)` that ONLY uses `x` and earlier gates `< t₀` (ZERO z' terms!)!
      let r_aff : MCAffine ((n + r) + t₀.val) :=
        ⟨a.const, Fin.addCases
          (Fin.addCases (fun i : Fin n => a.mask (Fin.castAdd t₀.val (Fin.castAdd (r + 1) i)))
            (fun _ : Fin r => (0 : ZMod 2)))
          (fun j : Fin t₀.val => a.mask (Fin.natAdd (n + (r + 1)) j))⟩
      -- Define `p₁ : BFun n` (ONLY depends on `x`!!):
      let p₁ : BFun n := fun x =>
        a.const + (∑ i : Fin n, a.mask (Fin.castAdd t₀.val (Fin.castAdd (r + 1) i)) * x i) +
        ∑ j : Fin t₀.val, a.mask (Fin.natAdd (n + (r + 1)) j) *
          P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩)
      -- Verify the 3 hypotheses of `PA.substLastAndDrop_allWires` at `y = Fin.append x z'`, `zl = p₁ x`!
      have hPA_gate : ∀ (v : Vec ((n + r) + 1)) (s : Fin (k' + 1)),
          PA.allWires v (Fin.natAdd ((n + r) + 1) s) = P.allWires (A v) (Fin.natAdd (n + (r + 1)) s) := by
        intro v s
        simpa [PA] using P.substAffine_allWires_gate 0 A v s
      have hPA_before : ∀ (x : Vec n) (z' : Vec r) (zl : ZMod 2) (s : Fin (k' + 1)), s.val < t₀.val →
          PA.allWires (Fin.snoc (Fin.append x z') zl) (Fin.natAdd ((n + r) + 1) s) =
          P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) s) := by
        intro x z' zl s hs
        rw [hPA_gate, hA_snoc, hbefore s hs x]
      have hPA_indep : ∀ (x : Vec n) (z' : Vec r) (s : Fin (k' + 1)), s.val < t₀.val →
          PA.allWires (Fin.snoc (Fin.append x z') (p₁ x)) (Fin.natAdd ((n + r) + 1) s) =
          PA.allWires (Fin.snoc (Fin.append x z') 0) (Fin.natAdd ((n + r) + 1) s) := by
        intro x z' s hs
        rw [hPA_before x z' (p₁ x) s hs, hPA_before x z' 0 s hs]
      have hPA_hz : ∀ (x : Vec n) (z' : Vec r),
          p₁ x = r_aff.const + (∑ i : Fin (n + r), r_aff.mask (Fin.castAdd t₀.val i) * Fin.append x z' i) +
            ∑ j : Fin t₀.val, r_aff.mask (Fin.natAdd (n + r) j) *
              PA.allWires (Fin.snoc (Fin.append x z') (p₁ x))
                (Fin.natAdd ((n + r) + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
        intro x z'
        simp only [r_aff, p₁, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
          Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hPA_before x z' (p₁ x) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩ j.isLt]
      have hPA_gt0 : ∀ (x : Vec n) (z' : Vec r),
          PA.allWires (Fin.snoc (Fin.append x z') (p₁ x)) (Fin.natAdd ((n + r) + 1) t₀) = 0 := by
        intro x z'
        rw [hPA_gate, hA_snoc]
        refine ha_kill x (s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z') ?_
        rw [Fin.sum_univ_add (a := n) (b := r + 1)]
        simp only [Fin.append_left, Fin.append_right]
        have hzsum : (∑ s : Fin (r + 1), a.mask (Fin.castAdd t₀.val (Fin.natAdd n s)) *
            s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z' s) = p₁ x := by
          rw [Fin.sum_univ_succAbove _ s₀]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ha_s₀, one_mul]
          change (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) +
            ∑ u : Fin r, l (s₀.succAbove u) * z' u = p₁ x
          rw [add_assoc, zmod2_add_self, add_zero]
        rw [hzsum]
        have hg_eq : ∀ j : Fin t₀.val,
            P.allWires (Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z'))
              (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) =
            P.allWires (Fin.append x 0)
              (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) :=
          fun j => hbefore ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩ j.isLt x _
        simp_rw [hg_eq]
        calc a.const + ((∑ i : Fin n, a.mask (Fin.castAdd t₀.val (Fin.castAdd (r + 1) i)) * x i) + p₁ x) +
              (∑ j : Fin t₀.val, a.mask (Fin.natAdd (n + (r + 1)) j) *
                P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩))
            = p₁ x + p₁ x := by dsimp only [p₁]; ring
          _ = 0 := zmod2_add_self _
      -- Build the `k'`-gate circuit `C₁ : MCCircuit (n + r) m`!
      let C₁ : MCCircuit (n + r) m :=
        ⟨k', PA.substLastAndDrop t₀ r_aff, fun j => (outA j).substLastAndDrop t₀ r_aff⟩
      let F₁ : Fin m → BFun (n + r) := fun j y =>
        let x : Vec n := fun i => y (Fin.castAdd r i)
        let z' : Vec r := fun u => y (Fin.natAdd n u)
        F j (Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z'))
      have hC₁_comp : C₁.computes F₁ := by
        intro y j
        let x : Vec n := fun i => y (Fin.castAdd r i)
        let z' : Vec r := fun u => y (Fin.natAdd n u)
        have hy : y = Fin.append x z' := by
          ext i; refine Fin.addCases (m := n) (n := r) ?_ ?_ i
          · intro a; simp [x, Fin.append_left]
          · intro b; simp [z', Fin.append_right]
        change C₁.eval y j = F j (Fin.append x (s₀.insertNth (α := fun _ => ZMod 2)
          (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z'))
        have hCA_pt := hCA_comp (Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') (p₁ x)) j
        dsimp only at hCA_pt
        rw [← hA_snoc x z' (p₁ x), ← hCA_pt]
        dsimp only [C₁, MCCircuit.eval]
        rw [hy]
        refine (outA j).substLastAndDrop_eval t₀ r_aff
          (PA.allWires (Fin.snoc (Fin.append x z') (p₁ x)))
          ((PA.substLastAndDrop t₀ r_aff).allWires (Fin.append x z'))
          (fun i => by rw [(PA.substLastAndDrop t₀ r_aff).allWires_castAdd, PA.allWires_castAdd, Fin.snoc_castSucc])
          (PA.substLastAndDrop_allWires t₀ r_aff (Fin.append x z') (p₁ x)
            (hPA_indep x z') (hPA_gt0 x z') (hPA_hz x z'))
          (hPA_gt0 x z') ?_
        rw [PA.allWires_castAdd, Fin.snoc_last]
        refine (hPA_hz x z').trans ?_
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [PA.allWires_castAdd, Fin.snoc_castSucc]
      -- Verify `F₁` is STILL linear in `z' : Vec r` with injective non-constant derivative map `T₁`!
      let F₀' : Fin m → BFun n := fun j x => F₀ j x + p₁ x * T j s₀ x
      let T' : Fin m → Fin r → BFun n := fun j u x =>
        T j (s₀.succAbove u) x + l (s₀.succAbove u) * T j s₀ x
      have hlin' : ∀ (j : Fin m) (x : Vec n) (z' : Vec r),
          F₁ j (Fin.append x z') = F₀' j x + ∑ u : Fin r, z' u * T' j u x := by
        intro j x z'
        dsimp only [F₁, F₀', T']
        simp_rw [Fin.append_left, Fin.append_right]
        rw [hlin, Fin.sum_univ_succAbove _ s₀]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [add_mul, Finset.sum_mul]
        have hcomb : (∑ u : Fin r, l (s₀.succAbove u) * z' u * T j s₀ x) +
            (∑ u : Fin r, z' u * T j (s₀.succAbove u) x) =
            ∑ u : Fin r, z' u * (T j (s₀.succAbove u) x + l (s₀.succAbove u) * T j s₀ x) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
        calc F₀ j x + ((p₁ x * T j s₀ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u * T j s₀ x) +
              ∑ u : Fin r, z' u * T j (s₀.succAbove u) x)
            = (F₀ j x + p₁ x * T j s₀ x) +
              ((∑ u : Fin r, l (s₀.succAbove u) * z' u * T j s₀ x) +
               ∑ u : Fin r, z' u * T j (s₀.succAbove u) x) := by ring
          _ = _ := by rw [hcomb]
      have hinj' : ∀ v' : Vec r, v' ≠ 0 → ∃ (j₀ : Fin m) (x₁ x₂ : Vec n),
          (∑ u : Fin r, v' u * T' j₀ u x₁) ≠ (∑ u : Fin r, v' u * T' j₀ u x₂) := by
        intro v' hv'
        let v : Vec (r + 1) := s₀.insertNth (∑ u : Fin r, l (s₀.succAbove u) * v' u) v'
        have hv : v ≠ 0 := by
          intro h0; apply hv'; ext u
          have := congr_fun h0 (s₀.succAbove u)
          simpa [v, Fin.insertNth_apply_succAbove] using this
        rcases hinj v hv with ⟨j₀, x₁, x₂, hne⟩
        refine ⟨j₀, x₁, x₂, ?_⟩
        have hrew : ∀ x : Vec n, (∑ u : Fin r, v' u * T' j₀ u x) = ∑ t : Fin (r + 1), v t * T j₀ t x := by
          intro x
          rw [Fin.sum_univ_succAbove _ s₀]
          simp only [v, T', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Finset.sum_mul,
            mul_add, Finset.sum_add_distrib]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun u _ => by ring
        rwa [hrew x₁, hrew x₂]
      -- Apply induction hypothesis to `C₁` (size `k'`)!
      rcases circuit_elim_subspace r F₀' T' hlin' hinj' C₁ hC₁_comp with ⟨hr_le, f', C', hC'sz, hC'comp⟩
      dsimp only [C₁] at hr_le hC'sz
      refine ⟨by omega,
        fun x => s₀.insertNth (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * f' x u) (f' x),
        C', by omega, fun x j => ?_⟩
      have hcomp := hC'comp x j
      dsimp only [F₁] at hcomp
      have hx : (fun i : Fin n => Fin.append x (f' x) (Fin.castAdd r i)) = x := by ext i; simp [Fin.append_left]
      have hz' : (fun u : Fin r => Fin.append x (f' x) (Fin.natAdd n u)) = f' x := by ext u; simp [Fin.append_right]
      simpa [hx, hz'] using hcomp

/-! ## Section 2: Translation/Basis Invariance of `MC` for Quadratic Maps, Output-Independence Bound, and All `a₁`-Orbits (`MC ≥ 7`) + `a₁ ∩ a₃` Subspaces (`MC ≥ 6`) -/

/-- Add an affine function `c + u · x` to an `MCAffine (n + g)` output wire. -/
def MCAffine.addInputAff {n g : ℕ} (a : MCAffine (n + g)) (c : ZMod 2) (u : Vec n) : MCAffine (n + g) where
  const := a.const + c
  mask idx := Fin.addCases
    (fun i : Fin n => a.mask (Fin.castAdd g i) + u i)
    (fun t : Fin g => a.mask (Fin.natAdd n t))
    idx

lemma MCAffine.addInputAff_eval {n g : ℕ} (a : MCAffine (n + g)) (c : ZMod 2) (u : Vec n)
    (P : MCProgram n g) (x : Vec n) :
    (a.addInputAff c u).eval (P.allWires x) = a.eval (P.allWires x) + (c + dotProduct u x) := by
  simp only [MCAffine.eval, MCAffine.addInputAff, dotProduct]
  rw [Fin.sum_univ_add (a := n) (b := g), Fin.sum_univ_add (a := n) (b := g)]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have h1 : (∑ i : Fin n, (a.mask (Fin.castAdd g i) + u i) * P.allWires x (Fin.castAdd g i)) =
      (∑ i : Fin n, a.mask (Fin.castAdd g i) * P.allWires x (Fin.castAdd g i)) +
      ∑ i : Fin n, u i * x i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [P.allWires_castAdd]; ring
  rw [h1]; ring

/-- Adding affine functions to the outputs of a circuit preserves `mcSize`! -/
lemma circuit_add_affine_outputs {n m : ℕ} {F G : Fin m → BFun n}
    (hG : ∀ j, IsAffine (G j)) (C : MCCircuit n m) (hC : C.computes F) :
    ∃ C' : MCCircuit n m, C'.mcSize = C.mcSize ∧ C'.computes (fun j x => F j x + G j x) := by
  classical
  choose c u hcu using hG
  refine ⟨⟨C.mcSize, C.program, fun j => (C.outputs j).addInputAff (c j) (u j)⟩, rfl, fun x j => ?_⟩
  change ((C.outputs j).addInputAff (c j) (u j)).eval (C.program.allWires x) = F j x + G j x
  rw [MCAffine.addInputAff_eval, ← hcu j x, ← hC x j]; rfl

/-- **Translation Invariance of Unrestricted `MC` for Quadratic Maps:**
For any quadratic map `F`, any shift `x₀`, and any linear map `ι`, a circuit computing `F(x₀ + ι y)`
yields a circuit of the EXACT SAME `mcSize` computing `F(ι y)`! -/
lemma circuit_drop_shift_of_isQuad {n n' m : ℕ} {F : Fin m → BFun n'}
    (hF : ∀ j, IsQuad (F j)) (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n')
    (C : MCCircuit n m) (hC : C.computes (fun j y => F j (x₀ + ι y))) :
    ∃ C' : MCCircuit n m, C'.mcSize = C.mcSize ∧ C'.computes (fun j y => F j (ι y)) := by
  let G : Fin m → BFun n := fun j y => F j x₀ + F j 0 + polarForm (F j) x₀ (ι y)
  have hG : ∀ j, IsAffine (G j) := by
    intro j
    refine ⟨F j x₀ + F j 0, fun i => dotProduct ((polarMat (F j)).mulVec x₀) (ι (Pi.single i 1)), fun y => ?_⟩
    dsimp only [G]
    rw [polarForm_symm, polarForm_eq_dotProduct_polarMat (hF j), dotProduct_comm]
    congr 1
    conv_lhs => rw [vec_eq_sum_single y]
    rw [map_sum]
    simp_rw [map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => by ring
  rcases circuit_add_affine_outputs hG C hC with ⟨C', hsz, hcomp⟩
  refine ⟨C', hsz, fun y j => ?_⟩
  rw [hcomp y j]
  dsimp only [G, polarForm]
  have hz : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
  calc F j (x₀ + ι y) + (F j x₀ + F j 0 + (F j (x₀ + ι y) + F j x₀ + F j (ι y) + F j 0))
      = (F j (x₀ + ι y) + F j (x₀ + ι y)) + (F j x₀ + F j x₀) + (F j 0 + F j 0) + F j (ι y) := by ring
    _ = F j (ι y) := by rw [hz (F j (x₀ + ι y)), hz (F j x₀), hz (F j 0)]; ring

/-- If `range ι₂ ≤ range ι₁`, we can pull back any circuit for `F ∘ ι₁` to one of the SAME size for `F ∘ ι₂`. -/
lemma circuit_change_embedding {n₁ n₂ n' m : ℕ} {F : Fin m → BFun n'}
    (ι₁ : Vec n₁ →ₗ[ZMod 2] Vec n') (ι₂ : Vec n₂ →ₗ[ZMod 2] Vec n')
    (hle : LinearMap.range ι₂ ≤ LinearMap.range ι₁)
    (C : MCCircuit n₁ m) (hC : C.computes (fun j y => F j (ι₁ y))) :
    ∃ C' : MCCircuit n₂ m, C'.mcSize = C.mcSize ∧ C'.computes (fun j y => F j (ι₂ y)) := by
  classical
  have hpre : ∀ i : Fin n₂, ∃ v : Vec n₁, ι₁ v = ι₂ (Pi.single i 1) := fun i =>
    hle ⟨Pi.single i 1, rfl⟩
  choose v hv using hpre
  let A : Vec n₂ →ₗ[ZMod 2] Vec n₁ :=
    { toFun := fun y => ∑ i : Fin n₂, y i • v i
      map_add' := fun y₁ y₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hιA : ∀ y : Vec n₂, ι₁ (A y) = ι₂ y := by
    intro y
    conv_rhs => rw [vec_eq_sum_single y]
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hv]
  refine ⟨C.compLinear A, rfl, fun y j => ?_⟩
  rw [C.compLinear_computes A hC y j]
  dsimp only
  rw [hιA y]

/-- Any two injective linear maps `Vec n →ₗ Vec (n + 1)` orthogonal to the same nonzero `w` have equal range! -/
lemma range_eq_of_injective_orth {n : ℕ} {w : Vec (n + 1)} (hw : w ≠ 0)
    (ι₁ ι₂ : Vec n →ₗ[ZMod 2] Vec (n + 1))
    (h1 : Function.Injective ι₁) (h2 : Function.Injective ι₂)
    (ho1 : ∀ y, dotProduct w (ι₁ y) = 0) (ho2 : ∀ y, dotProduct w (ι₂ y) = 0) :
    LinearMap.range ι₁ = LinearMap.range ι₂ := by
  let φ : Vec (n + 1) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => dotProduct w x
      map_add' := dotProduct_add w
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hsurj : Function.Surjective φ := by
    have hex : ∃ i₀ : Fin (n + 1), w i₀ = 1 := by
      by_contra h; push Not at h; apply hw; ext i
      rcases zmod2_eq_zero_or_one (w i) with h0 | h1; exact h0; exact (h i h1).elim
    rcases hex with ⟨i₀, hi₀⟩
    intro c; refine ⟨c • Pi.single i₀ 1, ?_⟩
    simp [φ, dotProduct_single, hi₀]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = n := by
    have h1' := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi (ZMod 2), Fintype.card_fin] at h1'
    omega
  have hle1 : LinearMap.range ι₁ ≤ LinearMap.ker φ := by rintro _ ⟨y, rfl⟩; exact ho1 y
  have hle2 : LinearMap.range ι₂ ≤ LinearMap.ker φ := by rintro _ ⟨y, rfl⟩; exact ho2 y
  have hr1 : Module.finrank (ZMod 2) (LinearMap.range ι₁) = n := by
    rw [LinearMap.finrank_range_of_inj h1, Module.finrank_pi (ZMod 2), Fintype.card_fin]
  have hr2 : Module.finrank (ZMod 2) (LinearMap.range ι₂) = n := by
    rw [LinearMap.finrank_range_of_inj h2, Module.finrank_pi (ZMod 2), Fintype.card_fin]
  have heq1 : LinearMap.range ι₁ = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle1 (by omega)
  have heq2 : LinearMap.range ι₂ = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle2 (by omega)
  rw [heq1, heq2]

/-- **Output Independence Lower Bound (`mcSize_ge_of_indep_mod_affine`):**
If the `m` outputs of `F : Fin m → BFun n` are linearly independent modulo affine functions
(`IsAffine (∑ j, c j • F j) → c = 0`), then EVERY unrestricted circuit computing `F` has `m ≤ C.mcSize`! -/
theorem mcSize_ge_of_indep_mod_affine {n m : ℕ} {F : Fin m → BFun n}
    (hindep : ∀ c : Fin m → ZMod 2, IsAffine (∑ j : Fin m, c j • F j) → c = 0)
    (C : MCCircuit n m) (hC : C.computes F) : m ≤ C.mcSize := by
  classical
  let π := (affineSubmodule n).mkQ
  have hli : LinearIndependent (ZMod 2) (fun j : Fin m => π (F j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : π (∑ j : Fin m, c j • F j) = 0 := by
      rw [map_sum]; simp_rw [map_smul]; exact hc
    have hmem : (∑ j : Fin m, c j • F j) ∈ affineSubmodule n := (Submodule.Quotient.mk_eq_zero _).mp hc'
    have hc0 := hindep c hmem
    intro j; exact congr_fun hc0 j
  have hsub : Submodule.span (ZMod 2) (Set.range fun j : Fin m => π (F j)) ≤
      Submodule.span (ZMod 2) (Set.range fun t : Fin C.mcSize => π (C.program.gateFun t)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hFj : F j ∈ wireSpan C.program C.mcSize := by
      have heq : F j = fun x => (C.outputs j).eval (C.program.allWires x) := funext fun x => (hC x j).symm
      rw [heq]; exact affine_eval_mem_wireSpan C.program (C.outputs j)
    rw [wireSpan, Submodule.mem_sup] at hFj
    rcases hFj with ⟨f_aff, hf_aff, f_g, hf_g, hsum⟩
    have hf0 : π f_aff = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hf_aff
    dsimp only
    rw [← hsum, map_add, hf0, zero_add]
    have hset : {f : BFun n | ∃ i : Fin C.mcSize, i.val < C.mcSize ∧ f = C.program.gateFun i} =
        Set.range (fun t : Fin C.mcSize => C.program.gateFun t) := by
      ext f; simp [eq_comm]
    rw [hset] at hf_g
    have hmap : π f_g ∈ Submodule.map π (Submodule.span (ZMod 2) (Set.range C.program.gateFun)) :=
      Submodule.mem_map_of_mem hf_g
    rwa [Submodule.map_span, ← Set.range_comp] at hmap
  have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun j : Fin m => π (F j))) = m := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h2 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun t : Fin C.mcSize => π (C.program.gateFun t))) ≤ C.mcSize := by
    calc Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun t : Fin C.mcSize => π (C.program.gateFun t)))
        ≤ (Set.range fun t : Fin C.mcSize => π (C.program.gateFun t)).toFinset.card :=
          finrank_span_le_card _
      _ = Fintype.card (Set.range fun t : Fin C.mcSize => π (C.program.gateFun t)) :=
          Set.toFinset_card _
      _ ≤ Fintype.card (Fin C.mcSize) := Fintype.card_range_le _
      _ = C.mcSize := Fintype.card_fin _
  have h3 := Submodule.finrank_mono hsub
  omega

/-- Every coordinate of `truncMul4` is quadratic (`IsQuad`). -/
lemma truncMul4_isQuad (j : Fin 4) : IsQuad (truncMul4 j) := by
  fin_cases j
  · exact isQuad_coord_mul 0 4
  · exact isQuad_add (isQuad_coord_mul 0 5) (isQuad_coord_mul 1 4)
  · exact isQuad_add (isQuad_add (isQuad_coord_mul 0 6) (isQuad_coord_mul 1 5)) (isQuad_coord_mul 2 4)
  · exact isQuad_add (isQuad_add (isQuad_add (isQuad_coord_mul 0 7) (isQuad_coord_mul 1 6))
      (isQuad_coord_mul 2 5)) (isQuad_coord_mul 3 4)

lemma polarForm_eq_zero_of_isAffine {n : ℕ} {f : BFun n} (hf : IsAffine f) (u v : Vec n) :
    polarForm f u v = 0 := by
  rcases hf with ⟨c, w, hw⟩
  unfold polarForm
  rw [hw (u + v), hw u, hw v, hw 0, dotProduct_add, dotProduct_zero]
  have hz : ∀ z : ZMod 2, z + z = 0 := zmod2_add_self
  calc c + (w ⬝ᵥ u + w ⬝ᵥ v) + (c + w ⬝ᵥ u) + (c + w ⬝ᵥ v) + (c + 0)
      = ((c + c) + (c + c)) + (w ⬝ᵥ u + w ⬝ᵥ u) + (w ⬝ᵥ v + w ⬝ᵥ v) := by ring
    _ = 0 := by rw [hz, hz, hz, hz]; ring

/-- **Core 4-Output Independence Lemma for `a₁`-Type Orbits (Type I: `a₁ = β • b₀`, `β ∈ {0, 1}`):**
For arbitrary (even nonlinear!) `f₂, f₃, f₄ : BFun 4`, the 4 substituted functions on `x = (a₀, a₂, b₀, b₁)`
are linearly independent mod `D₄`, so NO 3-AND circuit can compute them! -/
lemma a1_type1_indep_mod_affine (β : ZMod 2) (f₂ f₃ f₄ : BFun 4) :
    ∀ c : Fin 4 → ZMod 2,
      IsAffine (∑ j : Fin 4, c j •
        (match j with
        | 0 => fun x : Vec 4 => x 0 * x 2
        | 1 => fun x : Vec 4 => x 0 * x 3 + β * x 2 * x 2
        | 2 => fun x : Vec 4 => x 1 * x 2 + β * x 2 * x 3 + x 0 * f₂ x
        | 3 => fun x : Vec 4 => x 1 * x 3 + x 0 * f₃ x + x 2 * f₄ x)) → c = 0 := by
  intro c haff
  have hp : ∀ u v : Vec 4, polarForm (∑ j : Fin 4, c j •
      (match j with
      | 0 => fun x : Vec 4 => x 0 * x 2
      | 1 => fun x : Vec 4 => x 0 * x 3 + β * x 2 * x 2
      | 2 => fun x : Vec 4 => x 1 * x 2 + β * x 2 * x 3 + x 0 * f₂ x
      | 3 => fun x : Vec 4 => x 1 * x 3 + x 0 * f₃ x + x 2 * f₄ x)) u v = 0 :=
    fun u v => polarForm_eq_zero_of_isAffine haff u v
  have hc3 : c 3 = 0 := by
    have h := hp ![0, 1, 0, 0] ![0, 0, 0, 1]
    simp [polarForm, Fin.sum_univ_four] at h
    exact h
  have hc2 : c 2 = 0 := by
    have h := hp ![0, 1, 0, 0] ![0, 0, 1, 0]
    simp [polarForm, Fin.sum_univ_four, hc3] at h
    calc c 2 = c 2 + (c 1 * β + c 1 * β) := by rw [zmod2_add_self, add_zero]
      _ = 0 := by simpa [add_assoc, add_comm, add_left_comm] using h
  have hc0 : c 0 = 0 := by
    have h := hp ![1, 0, 0, 0] ![0, 0, 1, 0]
    simp [polarForm, Fin.sum_univ_four, hc2, hc3] at h
    calc c 0 = c 0 + (c 1 * β + c 1 * β) := by rw [zmod2_add_self, add_zero]
      _ = 0 := by simpa [add_assoc, add_comm, add_left_comm] using h
  have hc1 : c 1 = 0 := by
    have h := hp ![1, 0, 0, 0] ![0, 0, 0, 1]
    simp [polarForm, Fin.sum_univ_four, hc0, hc2, hc3] at h
    exact h
  ext j; fin_cases j <;> assumption

/-- **Core 4-Output Independence Lemma for `a₁`-Type Orbits (Type II: `a₁ = b₁`, coords `x = (a₀, w₂, b₀, b₁)`):**
For arbitrary (even nonlinear!) `f₂, f₃, f₄ : BFun 4`, the 4 substituted functions are linearly independent mod `D₄`! -/
lemma a1_type2_indep_mod_affine (f₂ f₃ f₄ : BFun 4) :
    ∀ c : Fin 4 → ZMod 2,
      IsAffine (∑ j : Fin 4, c j •
        (match j with
        | 0 => fun x : Vec 4 => x 0 * x 2
        | 1 => fun x : Vec 4 => (x 0 + x 2) * x 3
        | 2 => fun x : Vec 4 => x 2 * x 1 + x 3 * x 3 + (x 0 + x 2) * f₂ x
        | 3 => fun x : Vec 4 => x 3 * x 1 + x 0 * f₃ x + x 2 * f₄ x)) → c = 0 := by
  intro c haff
  have hp : ∀ u v : Vec 4, polarForm (∑ j : Fin 4, c j •
      (match j with
      | 0 => fun x : Vec 4 => x 0 * x 2
      | 1 => fun x : Vec 4 => (x 0 + x 2) * x 3
      | 2 => fun x : Vec 4 => x 2 * x 1 + x 3 * x 3 + (x 0 + x 2) * f₂ x
      | 3 => fun x : Vec 4 => x 3 * x 1 + x 0 * f₃ x + x 2 * f₄ x)) u v = 0 :=
    fun u v => polarForm_eq_zero_of_isAffine haff u v
  have hc3 : c 3 = 0 := by
    have h := hp ![0, 1, 0, 0] ![0, 0, 0, 1]
    simp [polarForm, Fin.sum_univ_four] at h
    calc c 3 = c 3 + (c 2 + c 2) := by rw [zmod2_add_self, add_zero]
      _ = 0 := by simpa [add_assoc, add_comm, add_left_comm] using h
  have hc2 : c 2 = 0 := by
    have h := hp ![0, 1, 0, 0] ![1, 0, 1, 0]
    simp [polarForm, Fin.sum_univ_four, hc3, zmod2_add_self, zmod2_mul_self] at h
    calc c 2 = c 2 + (c 0 + c 0) := by rw [zmod2_add_self, add_zero]
      _ = 0 := by simpa [add_assoc, add_comm, add_left_comm] using h
  have hc0 : c 0 = 0 := by
    have h := hp ![1, 0, 0, 0] ![0, 0, 1, 0]
    simp [polarForm, Fin.sum_univ_four, hc2, hc3, zmod2_add_self] at h
    exact h
  have hc1 : c 1 = 0 := by
    have h := hp ![1, 0, 0, 0] ![0, 0, 0, 1]
    simp [polarForm, Fin.sum_univ_four, hc0, hc2, hc3] at h
    exact h
  ext j; fin_cases j <;> assumption

/-- Canonical embedding of `{a₁ = β • b₀}` from `(x = (a₀, a₂, b₀, b₁), z = (b₂, b₃, a₃))` into `Vec 8`. -/
def embedA1Type1 (β : ZMod 2) : Vec (4 + 3) →ₗ[ZMod 2] Vec 8 where
  toFun v := ![v 0, β * v 2, v 1, v 6, v 2, v 3, v 4, v 5]
  map_add' v₁ v₂ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]

lemma embedA1Type1_inj (β : ZMod 2) : Function.Injective (embedA1Type1 β) := by
  intro v₁ v₂ h
  ext i; fin_cases i
  · exact congr_fun h 0
  · exact congr_fun h 2
  · exact congr_fun h 4
  · exact congr_fun h 5
  · exact congr_fun h 6
  · exact congr_fun h 7
  · exact congr_fun h 3

/-- Canonical embedding of `{a₁ = b₁}` from `(x = (a₀, w₂, b₀, b₁), z = (b₂, b₃, a₃))` (where `a₂ = w₂ + b₂`) into `Vec 8`. -/
def embedA1Type2 : Vec (4 + 3) →ₗ[ZMod 2] Vec 8 where
  toFun v := ![v 0, v 3, v 1 + v 4, v 6, v 2, v 3, v 4, v 5]
  map_add' v₁ v₂ := by ext i; fin_cases i <;> simp [add_assoc, add_comm, add_left_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_add]

lemma embedA1Type2_inj : Function.Injective embedA1Type2 := by
  intro v₁ v₂ h
  have h0 := congr_fun h 0; have h2 := congr_fun h 2; have h3 := congr_fun h 3
  have h4 := congr_fun h 4; have h5 := congr_fun h 5; have h6 := congr_fun h 6; have h7 := congr_fun h 7
  dsimp only [embedA1Type2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h2 h3 h4 h5 h6 h7
  have h1 : v₁ 1 = v₂ 1 := by
    calc v₁ 1 = (v₁ 1 + v₁ 4) + v₁ 4 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = (v₂ 1 + v₂ 4) + v₂ 4 := by rw [h2, h6]
      _ = v₂ 1 := by rw [add_assoc, zmod2_add_self, add_zero]
  ext i; fin_cases i <;> assumption

/-- **Theorem 2A (`mc_trunc4_a1_type1_ge_7`):**
Unrestricted `MC(TruncMul₄|_{a₁ = 0}) ≥ 7` and `MC(TruncMul₄|_{a₁ + b₀ = 0}) ≥ 7`! -/
theorem mc_trunc4_a1_type1_ge_7 (β : ZMod 2) (C : MCCircuit 7 4)
    (hC : C.computes (fun j v => truncMul4 j (embedA1Type1 β v))) : 7 ≤ C.mcSize := by
  let F₀ : Fin 4 → BFun 4 := fun j x =>
    match j with
    | 0 => x 0 * x 2
    | 1 => x 0 * x 3 + β * x 2 * x 2
    | 2 => x 1 * x 2 + β * x 2 * x 3
    | 3 => x 1 * x 3
  let T : Fin 4 → Fin 3 → BFun 4 := fun j t x =>
    match j.val, t.val with
    | 2, 0 => x 0
    | 3, 0 => β * x 2
    | 3, 1 => x 0
    | 3, 2 => x 2
    | _, _ => 0
  have hlin : ∀ (j : Fin 4) (x : Vec 4) (z : Vec 3),
      truncMul4 j (embedA1Type1 β (Fin.append x z)) = F₀ j x + ∑ t : Fin 3, z t * T j t x := by
    intro j x z
    have h0 : Fin.append x z (0 : Fin 7) = x 0 := Fin.append_left x z 0
    have h1 : Fin.append x z (1 : Fin 7) = x 1 := Fin.append_left x z 1
    have h2 : Fin.append x z (2 : Fin 7) = x 2 := Fin.append_left x z 2
    have h3 : Fin.append x z (3 : Fin 7) = x 3 := Fin.append_left x z 3
    have h4 : Fin.append x z (4 : Fin 7) = z 0 := Fin.append_right x z 0
    have h5 : Fin.append x z (5 : Fin 7) = z 1 := Fin.append_right x z 1
    have h6 : Fin.append x z (6 : Fin 7) = z 2 := Fin.append_right x z 2
    fin_cases j <;>
      (simp only [truncMul4, embedA1Type1, F₀, T, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        h0, h1, h2, h3, h4, h5, h6]; ring)
  have hinj : ∀ v : Vec 3, v ≠ 0 → ∃ (j₀ : Fin 4) (x₁ x₂ : Vec 4),
      (∑ t : Fin 3, v t * T j₀ t x₁) ≠ (∑ t : Fin 3, v t * T j₀ t x₂) := by
    intro v hv
    by_cases hv0 : v 0 = 1
    · refine ⟨2, ![0, 0, 0, 0], ![1, 0, 0, 0], ?_⟩
      simp [T, Fin.sum_univ_three, hv0]
    · have hv0' : v 0 = 0 := by rcases zmod2_eq_zero_or_one (v 0) with h | h; exact h; exact (hv0 h).elim
      by_cases hv1 : v 1 = 1
      · refine ⟨3, ![0, 0, 0, 0], ![1, 0, 0, 0], ?_⟩
        simp [T, Fin.sum_univ_three, hv0', hv1]
      · have hv1' : v 1 = 0 := by rcases zmod2_eq_zero_or_one (v 1) with h | h; exact h; exact (hv1 h).elim
        have hv2 : v 2 = 1 := by
          rcases zmod2_eq_zero_or_one (v 2) with h | h
          · exfalso; apply hv; ext i; fin_cases i <;> assumption
          · exact h
        refine ⟨3, ![0, 0, 0, 0], ![0, 0, 1, 0], ?_⟩
        simp [T, Fin.sum_univ_three, hv0', hv1', hv2]
  rcases circuit_elim_subspace 3 F₀ T hlin hinj C hC with ⟨h3, f, C', hC'sz, hC'comp⟩
  have h4 : 4 ≤ C'.mcSize := by
    refine mcSize_ge_of_indep_mod_affine ?_ C' hC'comp
    intro c hc
    refine a1_type1_indep_mod_affine β (fun x => f x 0) (fun x => f x 1) (fun x => β * f x 0 + f x 2) c ?_
    convert hc using 1
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [hlin]
    fin_cases j <;> simp [F₀, T, Fin.sum_univ_three] <;> ring
  omega

/-- **Theorem 2B (`mc_trunc4_a1_type2_ge_7`):**
Unrestricted `MC(TruncMul₄|_{a₁ + b₁ = 0}) ≥ 7`! -/
theorem mc_trunc4_a1_type2_ge_7 (C : MCCircuit 7 4)
    (hC : C.computes (fun j v => truncMul4 j (embedA1Type2 v))) : 7 ≤ C.mcSize := by
  let F₀ : Fin 4 → BFun 4 := fun j x =>
    match j with
    | 0 => x 0 * x 2
    | 1 => (x 0 + x 2) * x 3
    | 2 => x 2 * x 1 + x 3 * x 3
    | 3 => x 3 * x 1
  let T : Fin 4 → Fin 3 → BFun 4 := fun j t x =>
    match j.val, t.val with
    | 2, 0 => x 0 + x 2
    | 3, 1 => x 0
    | 3, 2 => x 2
    | _, _ => 0
  have hlin : ∀ (j : Fin 4) (x : Vec 4) (z : Vec 3),
      truncMul4 j (embedA1Type2 (Fin.append x z)) = F₀ j x + ∑ t : Fin 3, z t * T j t x := by
    intro j x z
    have h0 : Fin.append x z (0 : Fin 7) = x 0 := Fin.append_left x z 0
    have h1 : Fin.append x z (1 : Fin 7) = x 1 := Fin.append_left x z 1
    have h2 : Fin.append x z (2 : Fin 7) = x 2 := Fin.append_left x z 2
    have h3 : Fin.append x z (3 : Fin 7) = x 3 := Fin.append_left x z 3
    have h4 : Fin.append x z (4 : Fin 7) = z 0 := Fin.append_right x z 0
    have h5 : Fin.append x z (5 : Fin 7) = z 1 := Fin.append_right x z 1
    have h6 : Fin.append x z (6 : Fin 7) = z 2 := Fin.append_right x z 2
    fin_cases j
    · simp only [truncMul4, embedA1Type2, F₀, T, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val, h0, h2]; ring
    · simp only [truncMul4, embedA1Type2, F₀, T, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, h2, h3]; ring
    · simp only [truncMul4, embedA1Type2, F₀, T, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2, h3, h4]; ring
    · simp only [truncMul4, embedA1Type2, F₀, T, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        h0, h1, h2, h3, h4, h5, h6]
      have hz := zmod2_add_self (x 3 * z 0)
      calc x 0 * z 1 + x 3 * z 0 + (x 1 + z 0) * x 3 + z 2 * x 2
          = x 3 * x 1 + (z 0 * 0 + z 1 * x 0 + z 2 * x 2) + (x 3 * z 0 + x 3 * z 0) := by ring
        _ = x 3 * x 1 + (z 0 * 0 + z 1 * x 0 + z 2 * x 2) := by rw [hz, add_zero]
  have hinj : ∀ v : Vec 3, v ≠ 0 → ∃ (j₀ : Fin 4) (x₁ x₂ : Vec 4),
      (∑ t : Fin 3, v t * T j₀ t x₁) ≠ (∑ t : Fin 3, v t * T j₀ t x₂) := by
    intro v hv
    by_cases hv0 : v 0 = 1
    · refine ⟨2, ![0, 0, 0, 0], ![1, 0, 0, 0], ?_⟩
      simp [T, Fin.sum_univ_three, hv0]
    · have hv0' : v 0 = 0 := by rcases zmod2_eq_zero_or_one (v 0) with h | h; exact h; exact (hv0 h).elim
      by_cases hv1 : v 1 = 1
      · refine ⟨3, ![0, 0, 0, 0], ![1, 0, 0, 0], ?_⟩
        simp [T, Fin.sum_univ_three, hv0', hv1]
      · have hv1' : v 1 = 0 := by rcases zmod2_eq_zero_or_one (v 1) with h | h; exact h; exact (hv1 h).elim
        have hv2 : v 2 = 1 := by
          rcases zmod2_eq_zero_or_one (v 2) with h | h
          · exfalso; apply hv; ext i; fin_cases i <;> assumption
          · exact h
        refine ⟨3, ![0, 0, 0, 0], ![0, 0, 1, 0], ?_⟩
        simp [T, Fin.sum_univ_three, hv0', hv1', hv2]
  rcases circuit_elim_subspace 3 F₀ T hlin hinj C hC with ⟨h3, f, C', hC'sz, hC'comp⟩
  have h4 : 4 ≤ C'.mcSize := by
    refine mcSize_ge_of_indep_mod_affine ?_ C' hC'comp
    intro c hc
    refine a1_type2_indep_mod_affine (fun x => f x 0) (fun x => f x 1) (fun x => f x 2) c ?_
    convert hc using 1
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [hlin]
    fin_cases j <;> simp [F₀, T, Fin.sum_univ_three] <;> ring
  omega

/-- **Theorem 2C (`mc_trunc4_a1_inter_a3_ge_6`):**
ANY `a₁`-orbit rep (`a₁ = 0`, `a₁ = b₀`, or `a₁ = b₁`) intersected with ANY hyperplane
`α a₃ + β' b₃ = L(a₀..b₂)` with `(α, β') ≠ (0, 0)` has unrestricted **`MC ≥ 6`**!
(Uniformly kills all 10 `a₁`-type codimension-2 survivors on the 5 `a₃`-orbits!) -/
theorem mc_trunc4_a1_type1_inter_a3_ge_6 (β α γ : ZMod 2) (L : Vec 5) :
    let ι : Vec (4 + 2) →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v =>
          let x : Vec 4 := fun i => v (Fin.castAdd 2 i)
          let b₂ : ZMod 2 := v 4
          let w : ZMod 2 := v 5
          let Lval : ZMod 2 := L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3 + L 4 * b₂
          let b₃ : ZMod 2 := if α = 1 then w else Lval
          let a₃ : ZMod 2 := if α = 1 then γ * w + Lval else w
          ![x 0, β * x 2, x 1, a₃, x 2, x 3, b₂, b₃]
        map_add' := fun v₁ v₂ => by
          ext i; fin_cases i <;> dsimp only [Pi.add_apply] <;> split_ifs <;> simp <;> ring
        map_smul' := fun c v => by
          ext i; fin_cases i <;> dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
            split_ifs <;> simp <;> ring }
    ∀ C : MCCircuit 6 4, C.computes (fun j v => truncMul4 j (ι v)) → 6 ≤ C.mcSize := by
  intro ι C hC
  let Lx : BFun 4 := fun x => L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3
  let F₀ : Fin 4 → BFun 4 := fun j x =>
    match j with
    | 0 => x 0 * x 2
    | 1 => x 0 * x 3 + β * x 2 * x 2
    | 2 => x 1 * x 2 + β * x 2 * x 3
    | 3 => x 1 * x 3 + (if α = 1 then x 2 * Lx x else x 0 * Lx x)
  let T : Fin 4 → Fin 2 → BFun 4 := fun j t x =>
    match j.val, t.val with
    | 2, 0 => x 0
    | 3, 0 => β * x 2 + (if α = 1 then L 4 * x 2 else L 4 * x 0)
    | 3, 1 => if α = 1 then x 0 + γ * x 2 else x 2
    | _, _ => 0
  have hlin : ∀ (j : Fin 4) (x : Vec 4) (z : Vec 2),
      truncMul4 j (ι (Fin.append x z)) = F₀ j x + ∑ t : Fin 2, z t * T j t x := by
    intro j x z
    have hx0 : Fin.append x z (Fin.castAdd 2 0) = x 0 := Fin.append_left x z 0
    have hx1 : Fin.append x z (Fin.castAdd 2 1) = x 1 := Fin.append_left x z 1
    have hx2 : Fin.append x z (Fin.castAdd 2 2) = x 2 := Fin.append_left x z 2
    have hx3 : Fin.append x z (Fin.castAdd 2 3) = x 3 := Fin.append_left x z 3
    have hz0 : Fin.append x z (4 : Fin 6) = z 0 := Fin.append_right x z 0
    have hz1 : Fin.append x z (5 : Fin 6) = z 1 := Fin.append_right x z 1
    fin_cases j <;>
      (simp only [truncMul4, ι, F₀, T, Lx, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hx0, hx1, hx2, hx3, hz0, hz1]
       try split_ifs
       all_goals ring)
  have hinj : ∀ v : Vec 2, v ≠ 0 → ∃ (j₀ : Fin 4) (x₁ x₂ : Vec 4),
      (∑ t : Fin 2, v t * T j₀ t x₁) ≠ (∑ t : Fin 2, v t * T j₀ t x₂) := by
    intro v hv
    by_cases hv0 : v 0 = 1
    · refine ⟨2, ![0, 0, 0, 0], ![1, 0, 0, 0], ?_⟩
      simp [T, Fin.sum_univ_two, hv0]
    · have hv0' : v 0 = 0 := by rcases zmod2_eq_zero_or_one (v 0) with h | h; exact h; exact (hv0 h).elim
      have hv1 : v 1 = 1 := by
        rcases zmod2_eq_zero_or_one (v 1) with h | h
        · exfalso; apply hv; ext i; fin_cases i <;> assumption
        · exact h
      by_cases hα : α = 1
      · refine ⟨3, ![0, 0, 0, 0], ![1, 0, 0, 0], ?_⟩
        simp [T, Fin.sum_univ_two, hv0', hv1, hα]
      · refine ⟨3, ![0, 0, 0, 0], ![0, 0, 1, 0], ?_⟩
        simp [T, Fin.sum_univ_two, hv0', hv1, hα]
  rcases circuit_elim_subspace 2 F₀ T hlin hinj C hC with ⟨h2, f, C', hC'sz, hC'comp⟩
  have h4 : 4 ≤ C'.mcSize := by
    refine mcSize_ge_of_indep_mod_affine ?_ C' hC'comp
    intro c hc
    refine a1_type1_indep_mod_affine β (fun x => f x 0)
      (fun x => if α = 1 then f x 1 else Lx x + L 4 * f x 0)
      (fun x => if α = 1 then Lx x + (β + L 4) * f x 0 + γ * f x 1 else β * f x 0 + f x 1) c ?_
    convert hc using 1
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [hlin]
    fin_cases j <;> (simp only [F₀, T, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]; (try split_ifs); all_goals ring)
  omega

theorem mc_trunc4_a1_type2_inter_a3_ge_6 (α γ : ZMod 2) (L : Vec 5) :
    let ι : Vec (4 + 2) →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v =>
          let x : Vec 4 := fun i => v (Fin.castAdd 2 i)
          let b₂ : ZMod 2 := v 4
          let w : ZMod 2 := v 5
          let Lval : ZMod 2 := L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3 + L 4 * b₂
          let b₃ : ZMod 2 := if α = 1 then w else Lval
          let a₃ : ZMod 2 := if α = 1 then γ * w + Lval else w
          ![x 0, x 3, x 1 + b₂, a₃, x 2, x 3, b₂, b₃]
        map_add' := fun v₁ v₂ => by
          ext i; fin_cases i <;> dsimp only [Pi.add_apply] <;> split_ifs <;> simp <;> ring
        map_smul' := fun c v => by
          ext i; fin_cases i <;> dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
            split_ifs <;> simp <;> ring }
    ∀ C : MCCircuit 6 4, C.computes (fun j v => truncMul4 j (ι v)) → 6 ≤ C.mcSize := by
  intro ι C hC
  let Lx : BFun 4 := fun x => L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3
  let F₀ : Fin 4 → BFun 4 := fun j x =>
    match j with
    | 0 => x 0 * x 2
    | 1 => (x 0 + x 2) * x 3
    | 2 => x 2 * x 1 + x 3 * x 3
    | 3 => x 3 * x 1 + (if α = 1 then x 2 * Lx x else x 0 * Lx x)
  let T : Fin 4 → Fin 2 → BFun 4 := fun j t x =>
    match j.val, t.val with
    | 2, 0 => x 0 + x 2
    | 3, 0 => if α = 1 then L 4 * x 2 else L 4 * x 0
    | 3, 1 => if α = 1 then x 0 + γ * x 2 else x 2
    | _, _ => 0
  have hlin : ∀ (j : Fin 4) (x : Vec 4) (z : Vec 2),
      truncMul4 j (ι (Fin.append x z)) = F₀ j x + ∑ t : Fin 2, z t * T j t x := by
    intro j x z
    have hx0 : Fin.append x z (Fin.castAdd 2 0) = x 0 := Fin.append_left x z 0
    have hx1 : Fin.append x z (Fin.castAdd 2 1) = x 1 := Fin.append_left x z 1
    have hx2 : Fin.append x z (Fin.castAdd 2 2) = x 2 := Fin.append_left x z 2
    have hx3 : Fin.append x z (Fin.castAdd 2 3) = x 3 := Fin.append_left x z 3
    have hz0 : Fin.append x z (4 : Fin 6) = z 0 := Fin.append_right x z 0
    have hz1 : Fin.append x z (5 : Fin 6) = z 1 := Fin.append_right x z 1
    have h2 : (2 : ZMod 2) = 0 := rfl
    fin_cases j
    · simp only [truncMul4, ι, F₀, T, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val, hx0, hx2]; ring
    · simp only [truncMul4, ι, F₀, T, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx2, hx3]; ring
    · simp only [truncMul4, ι, F₀, T, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1, hx2, hx3, hz0]; ring
    · simp only [truncMul4, ι, F₀, T, Lx, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1, hx2, hx3, hz0, hz1]
      split_ifs
      · calc x 0 * z 1 + x 3 * z 0 + (x 1 + z 0) * x 3 + (γ * z 1 + (L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3 + L 4 * z 0)) * x 2
            = x 3 * x 1 + x 2 * (L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3) +
              (z 0 * (L 4 * x 2) + z 1 * (x 0 + γ * x 2)) + 2 * (x 3 * z 0) := by ring
          _ = _ := by rw [h2, zero_mul, add_zero]
      · calc x 0 * (L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3 + L 4 * z 0) + x 3 * z 0 + (x 1 + z 0) * x 3 + z 1 * x 2
            = x 3 * x 1 + x 0 * (L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3) +
              (z 0 * (L 4 * x 0) + z 1 * x 2) + 2 * (x 3 * z 0) := by ring
          _ = _ := by rw [h2, zero_mul, add_zero]
  have hinj : ∀ v : Vec 2, v ≠ 0 → ∃ (j₀ : Fin 4) (x₁ x₂ : Vec 4),
      (∑ t : Fin 2, v t * T j₀ t x₁) ≠ (∑ t : Fin 2, v t * T j₀ t x₂) := by
    intro v hv
    by_cases hv0 : v 0 = 1
    · refine ⟨2, ![0, 0, 0, 0], ![1, 0, 0, 0], ?_⟩
      simp [T, Fin.sum_univ_two, hv0]
    · have hv0' : v 0 = 0 := by rcases zmod2_eq_zero_or_one (v 0) with h | h; exact h; exact (hv0 h).elim
      have hv1 : v 1 = 1 := by
        rcases zmod2_eq_zero_or_one (v 1) with h | h
        · exfalso; apply hv; ext i; fin_cases i <;> assumption
        · exact h
      by_cases hα : α = 1
      · refine ⟨3, ![0, 0, 0, 0], ![1, 0, 0, 0], ?_⟩
        simp [T, Fin.sum_univ_two, hv0', hv1, hα]
      · refine ⟨3, ![0, 0, 0, 0], ![0, 0, 1, 0], ?_⟩
        simp [T, Fin.sum_univ_two, hv0', hv1, hα]
  rcases circuit_elim_subspace 2 F₀ T hlin hinj C hC with ⟨h2, f, C', hC'sz, hC'comp⟩
  have h4 : 4 ≤ C'.mcSize := by
    refine mcSize_ge_of_indep_mod_affine ?_ C' hC'comp
    intro c hc
    refine a1_type2_indep_mod_affine (fun x => f x 0)
      (fun x => if α = 1 then f x 1 else Lx x + L 4 * f x 0)
      (fun x => if α = 1 then Lx x + L 4 * f x 0 + γ * f x 1 else f x 1) c ?_
    convert hc using 1
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; rw [hlin]
    fin_cases j <;> (simp only [F₀, T, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]; (try split_ifs); all_goals ring)
  omega

/-! ## Track 13, Section 3: Pfaffian Rank-4 Certifier, Zero-Slack 4-AND Impossibility on `𝔽₂⁵`, and All 4 `a₂`-Orbits (`MC ≥ 7`) + `a₂ ∩ a₃` (`MC ≥ 6`) -/

/-- 4×4 Pfaffian of an alternating matrix `M` over `𝔽₂` on indices `(i₀, i₁, i₂, i₃)`. -/
def pf4 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i₀ i₁ i₂ i₃ : Fin n) : ZMod 2 :=
  M i₀ i₁ * M i₂ i₃ + M i₀ i₂ * M i₁ i₃ + M i₀ i₃ * M i₁ i₂

lemma pf4_mat_inv (s01 s02 s03 s12 s13 s23 : ZMod 2)
    (hpf : s01 * s23 + s02 * s13 + s03 * s12 = 1) :
    Matrix.of ![![0, s23, s13, s12], ![s23, 0, s03, s02], ![s13, s03, 0, s01], ![s12, s02, s01, 0]] *
    Matrix.of ![![0, s01, s02, s03], ![s01, 0, s12, s13], ![s02, s12, 0, s23], ![s03, s13, s23, 0]] =
    (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  revert s01 s02 s03 s12 s13 s23 hpf; decide

/-- **Pfaffian Rank-4 Certifier (`pf4_eq_one_imp_rank_ge_4`):**
For ANY alternating matrix `M` over `𝔽₂` (`M i i = 0`, `M i j = M j i`), if some 4×4
principal Pfaffian equals `1`, then `4 ≤ M.rank`! -/
theorem pf4_eq_one_imp_rank_ge_4 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdiag : ∀ i, M i i = 0) (hsym : ∀ i j, M i j = M j i)
    (i₀ i₁ i₂ i₃ : Fin n) (hpf : pf4 M i₀ i₁ i₂ i₃ = 1) : 4 ≤ M.rank := by
  let idx : Fin 4 → Fin n := ![i₀, i₁, i₂, i₃]
  let S : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun r c => M (idx r) (idx c)
  let T : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    Matrix.of ![![0, S 2 3, S 1 3, S 1 2], ![S 2 3, 0, S 0 3, S 0 2],
      ![S 1 3, S 0 3, 0, S 0 1], ![S 1 2, S 0 2, S 0 1, 0]]
  have hSeq : S = Matrix.of ![![0, S 0 1, S 0 2, S 0 3], ![S 0 1, 0, S 1 2, S 1 3],
      ![S 0 2, S 1 2, 0, S 2 3], ![S 0 3, S 1 3, S 2 3, 0]] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      first | exact hdiag _ | rfl | exact hsym _ _
  have hTS : T * S = 1 := by
    rw [hSeq]; exact pf4_mat_inv (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) hpf
  have hli : LinearIndependent (ZMod 2)
      (fun k : Fin 4 => (⟨M.mulVec (Pi.single (idx k) 1),
        LinearMap.mem_range_self M.mulVecLin _⟩ : LinearMap.range M.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : (∑ k : Fin 4, c k • M.mulVec (Pi.single (idx k) 1)) = 0 := by
      have h := congr_arg Subtype.val hc
      simpa using h
    have hSc : S.mulVec c = 0 := by
      ext r
      have hr := congr_fun hvec (idx r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hr
      simpa [S, Matrix.mulVec, dotProduct, mul_comm] using hr
    have hc0 : c = 0 := by
      calc c = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).mulVec c := (Matrix.one_mulVec c).symm
        _ = (T * S).mulVec c := by rw [hTS]
        _ = T.mulVec (S.mulVec c) := by rw [Matrix.mulVec_mulVec]
        _ = T.mulVec 0 := by rw [hSc]
        _ = 0 := Matrix.mulVec_zero T
    intro k; exact congr_fun hc0 k
  have hcard := hli.fintype_card_le_finrank
  simpa [Matrix.rank, Fintype.card_fin] using hcard

lemma wedgeMat_rank_le_two {n : ℕ} (u v : Vec n) : (wedgeMat u v).rank ≤ 2 := by
  have hle : LinearMap.range (wedgeMat u v).mulVecLin ≤ Submodule.span (ZMod 2) ({u, v} : Set (Vec n)) := by
    rintro _ ⟨x, rfl⟩
    have hmv : (wedgeMat u v).mulVec x = (dotProduct v x) • u + (dotProduct u x) • v := by
      ext a
      simp only [Matrix.mulVec, dotProduct, wedgeMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_; ring
    change (wedgeMat u v).mulVec x ∈ Submodule.span (ZMod 2) {u, v}
    rw [hmv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u {v})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))
  calc (wedgeMat u v).rank
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, v} : Set (Vec n))) :=
        Submodule.finrank_mono hle
    _ ≤ ({u, v} : Finset (Vec n)).card := by
        simpa [Set.toFinset_insert, Set.toFinset_singleton] using
          finrank_span_le_card (R := ZMod 2) ({u, v} : Set (Vec n))
    _ ≤ 2 := Finset.card_le_two

lemma quadRank_aff_mul_le_two {n : ℕ} {f g : BFun n} (hf : IsAffine f) (hg : IsAffine g) :
    quadRank (f * g) ≤ 2 := by
  rcases hf with ⟨c₁, u₁, hf'⟩
  rcases hg with ⟨c₂, u₂, hg'⟩
  have hfg : f * g = fun x => (c₁ + u₁ ⬝ᵥ x) * (c₂ + u₂ ⬝ᵥ x) := by
    ext x; simp [Pi.mul_apply, hf' x, hg' x]
  rw [quadRank, hfg, polarMat_aff_mul]
  exact wedgeMat_rank_le_two u₁ u₂

lemma quadRank_add_affine {n : ℕ} (f d : BFun n) (hd : IsAffine d) :
    quadRank (f + d) = quadRank f := by
  have hd0 : polarMat d = 0 := ((isAffine_iff_isQuad_polarMat_zero d).mp hd).2
  simp [quadRank, polarMat_add, hd0]

lemma isQuad_aff_mul {n : ℕ} (c₁ c₂ : ZMod 2) (u₁ u₂ : Vec n) :
    IsQuad (fun x : Vec n => (c₁ + u₁ ⬝ᵥ x) * (c₂ + u₂ ⬝ᵥ x)) := by
  have heq : (fun x : Vec n => (c₁ + u₁ ⬝ᵥ x) * (c₂ + u₂ ⬝ᵥ x)) =
      (fun x => c₁ * c₂ + (c₂ • u₁ + c₁ • u₂) ⬝ᵥ x) +
      ∑ i : Fin n, ∑ j : Fin n, (u₁ i * u₂ j) • (fun x : Vec n => x i * x j) := by
    ext x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    have h1 : ∑ i : Fin n, (c₂ * u₁ i + c₁ * u₂ i) * x i =
        c₂ * (∑ i : Fin n, u₁ i * x i) + c₁ * (∑ i : Fin n, u₂ i * x i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin n, ∑ j : Fin n, u₁ i * u₂ j * (x i * x j) =
        (∑ i : Fin n, u₁ i * x i) * (∑ j : Fin n, u₂ j * x j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]; ring
  rw [heq]
  refine isQuad_add (isQuad_of_isAffine ⟨c₁ * c₂, c₂ • u₁ + c₁ • u₂, fun _ => rfl⟩) ?_
  exact Submodule.sum_mem (quadSubmodule n) fun i _ =>
    Submodule.sum_mem (quadSubmodule n) fun j _ =>
      Submodule.smul_mem (quadSubmodule n) _ (isQuad_coord_mul i j)

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by rw [zmod2_add_self, add_zero]
    _ = (a + b) + b := by ring
    _ = b := by rw [h, zero_add]

/-- The 4 `a₂`-orbit linear forms `L(a₀, a₁, b₀, b₁, b₂) ∈ {0, b₀, b₁, b₂}` on `Vec 5`. -/
def a2L (opt : Fin 4) (x : Vec 5) : ZMod 2 :=
  match opt.val with
  | 0 => 0
  | 1 => x 2
  | 2 => x 3
  | _ => x 4

def a2C0 : BFun 5 := fun x => x 0 * x 2
def a2C1 : BFun 5 := fun x => x 0 * x 3 + x 1 * x 2
def a2C2 (opt : Fin 4) : BFun 5 := fun x => x 0 * x 4 + x 1 * x 3 + a2L opt x * x 2
def a2C3Base (opt : Fin 4) : BFun 5 := fun x => x 1 * x 4 + a2L opt x * x 3

def a2SubMap (opt : Fin 4) (f₁ f₂ : BFun 5) : Fin 4 → BFun 5
  | 0 => a2C0
  | 1 => a2C1
  | 2 => a2C2 opt
  | 3 => fun x => a2C3Base opt x + x 0 * f₁ x + x 2 * f₂ x

lemma a2C0_isQuad : IsQuad a2C0 := isQuad_coord_mul 0 2
lemma a2C1_isQuad : IsQuad a2C1 := isQuad_add (isQuad_coord_mul 0 3) (isQuad_coord_mul 1 2)
lemma a2C2_isQuad (opt : Fin 4) : IsQuad (a2C2 opt) := by
  fin_cases opt
  · show IsQuad (fun x : Vec 5 => x 0 * x 4 + x 1 * x 3 + 0 * x 2)
    have : (fun x : Vec 5 => x 0 * x 4 + x 1 * x 3 + 0 * x 2) = fun x => x 0 * x 4 + x 1 * x 3 := by
      ext x; ring
    rw [this]; exact isQuad_add (isQuad_coord_mul 0 4) (isQuad_coord_mul 1 3)
  · exact isQuad_add (isQuad_add (isQuad_coord_mul 0 4) (isQuad_coord_mul 1 3)) (isQuad_coord_mul 2 2)
  · exact isQuad_add (isQuad_add (isQuad_coord_mul 0 4) (isQuad_coord_mul 1 3)) (isQuad_coord_mul 3 2)
  · exact isQuad_add (isQuad_add (isQuad_coord_mul 0 4) (isQuad_coord_mul 1 3)) (isQuad_coord_mul 4 2)

lemma a2C3Base_isQuad (opt : Fin 4) : IsQuad (a2C3Base opt) := by
  fin_cases opt
  · show IsQuad (a2C3Base 0)
    have : a2C3Base 0 = fun x : Vec 5 => x 1 * x 4 := by ext x; simp [a2C3Base, a2L]
    rw [this]; exact isQuad_coord_mul 1 4
  · exact isQuad_add (isQuad_coord_mul 1 4) (isQuad_coord_mul 2 3)
  · exact isQuad_add (isQuad_coord_mul 1 4) (isQuad_coord_mul 3 3)
  · exact isQuad_add (isQuad_coord_mul 1 4) (isQuad_coord_mul 4 3)

/-- For arbitrary (even nonlinear!) `f₁, f₂ : BFun 5`, the 4 outputs of `a2SubMap opt f₁ f₂`
are always linearly independent modulo affine functions! -/
lemma a2SubMap_indep_mod_affine (opt : Fin 4) (f₁ f₂ : BFun 5) :
    ∀ c : Fin 4 → ZMod 2, IsAffine (∑ j : Fin 4, c j • a2SubMap opt f₁ f₂ j) → c = 0 := by
  intro c haff
  have hp : ∀ u v : Vec 5, polarForm (∑ j : Fin 4, c j • a2SubMap opt f₁ f₂ j) u v = 0 :=
    fun u v => polarForm_eq_zero_of_isAffine haff u v
  have hc3 : c 3 = 0 := by
    have h := hp ![0, 1, 0, 0, 0] ![0, 0, 0, 0, 1]
    fin_cases opt <;> (simp [polarForm, Fin.sum_univ_four, a2SubMap, a2C0, a2C1, a2C2, a2C3Base, a2L] at h; exact h)
  have hc2 : c 2 = 0 := by
    have h := hp ![0, 1, 0, 0, 0] ![0, 0, 0, 1, 0]
    fin_cases opt <;> (simp [polarForm, Fin.sum_univ_four, a2SubMap, a2C0, a2C1, a2C2, a2L, hc3] at h; exact h)
  have hc1 : c 1 = 0 := by
    have h := hp ![1, 0, 0, 0, 0] ![0, 0, 0, 1, 0]
    simp [polarForm, Fin.sum_univ_four, a2SubMap, a2C0, a2C1, hc2, hc3] at h
    exact h
  have hc0 : c 0 = 0 := by
    have h := hp ![1, 0, 0, 0, 0] ![0, 0, 1, 0, 0]
    simp [polarForm, Fin.sum_univ_four, a2SubMap, a2C0, hc1, hc2, hc3] at h
    exact h
  ext j; fin_cases j <;> assumption

/-- Unique rank-`≤ 2` element in `span(a2C0, a2C1, a2C2 opt)` is `a2C0`! -/
lemma a2_span3_rk2_eq (opt : Fin 4) (c₀ c₁ c₂ : ZMod 2)
    (hr : quadRank (c₀ • a2C0 + c₁ • a2C1 + c₂ • a2C2 opt) ≤ 2) :
    c₁ = 0 ∧ c₂ = 0 := by
  set f := c₀ • a2C0 + c₁ • a2C1 + c₂ • a2C2 opt
  have hdiag : ∀ i, polarMat f i i = 0 := polarMat_diag f
  have hsym : ∀ i j, polarMat f i j = polarMat f j i := fun i j =>
    congr_fun (congr_fun (polarMat_transpose f) j) i
  have hc2 : c₂ = 0 := by
    rcases zmod2_eq_zero_or_one c₂ with h | h
    · exact h
    · exfalso
      have hpf : pf4 (polarMat f) 0 1 3 4 = 1 := by
        fin_cases opt <;> simp [pf4, f, h, a2C0, a2C1, a2C2, a2L, polarMat, polarForm]
      have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat f) hdiag hsym 0 1 3 4 hpf
      unfold quadRank at hr; omega
  have hc1 : c₁ = 0 := by
    rcases zmod2_eq_zero_or_one c₁ with h | h
    · exact h
    · exfalso
      have hpf : pf4 (polarMat f) 0 1 2 3 = 1 := by
        simp [pf4, f, h, hc2, a2C0, a2C1, polarMat, polarForm]
      have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat f) hdiag hsym 0 1 2 3 hpf
      unfold quadRank at hr; omega
  exact ⟨hc1, hc2⟩

/-- **Analytic Pfaffian Expansion on `(0, 1, 3, 4)` (`a2_pf4_linear_eq`):**
Whenever `M 1 3 = 0` and `M 1 4 = 1`, the `(0, 1, 3, 4)` Pfaffian of
`a • polarMat a2C0 + b • polarMat a2C1 + c • polarMat (a2C2 opt) + M` (the `d = 1` slice) simplifies
over `𝔽₂` (using `c^2 = c`) to an exact affine function of `(b, c)`, yielding the homogeneous linear
mask obstruction in `a2_rk2_mask_hyperplane`.
*(Analytic simplification credited to Astra-6.3, eliminating the earlier 512-case `Alt5` enumeration;
requires no condition on `M 3 4`.)* -/
theorem a2_pf4_linear_eq (opt : Fin 4) (M : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (h13 : M 1 3 = 0) (h14 : M 1 4 = 1) (a b c : ZMod 2) :
    pf4 (a • polarMat a2C0 + b • polarMat a2C1 + c • polarMat (a2C2 opt) + M) 0 1 3 4 =
      b + (1 + M 0 4) * c + (M 0 3 + M 0 1 * M 3 4) := by
  fin_cases opt <;>
    simp [pf4, a2C0, a2C1, a2C2, a2L, polarMat, polarForm, h13, h14] <;>
    ring_nf <;> simp [show c ^ 2 = c from (pow_two c).trans (zmod2_mul_self c)] <;> ring

/-- **Analytic Rank-`≤ 2` Hyperplane Obstruction (`a2_rk2_mask_hyperplane`):**
For any alternating 5×5 matrix `M` with `M 1 3 = 0` and `M 1 4 = 1`, every mask `(a, b, c, d)`
for which `a • polarMat a2C0 + b • polarMat a2C1 + c • polarMat (a2C2 opt) + d • M` has rank `≤ 2`
satisfies the explicit linear relation `b + (1 + M 0 4) * c + (M 0 3 + M 0 1 * M 3 4) * d = 0`.
*(Credited to Astra-6.3.)* -/
theorem a2_rk2_mask_hyperplane (opt : Fin 4) (M : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (hdiag : ∀ i, M i i = 0) (hsym : ∀ i j, M i j = M j i)
    (h13 : M 1 3 = 0) (h14 : M 1 4 = 1) (a b c d : ZMod 2)
    (hr : (a • polarMat a2C0 + b • polarMat a2C1 + c • polarMat (a2C2 opt) + d • M).rank ≤ 2) :
    b + (1 + M 0 4) * c + (M 0 3 + M 0 1 * M 3 4) * d = 0 := by
  rcases zmod2_eq_zero_or_one d with rfl | rfl
  · have hr' : quadRank (a • a2C0 + b • a2C1 + c • a2C2 opt) ≤ 2 := by
      unfold quadRank
      simp only [polarMat_add, polarMat_smul]
      simpa only [zero_smul, add_zero] using hr
    obtain ⟨hb, hc⟩ := a2_span3_rk2_eq opt a b c hr'
    simp [hb, hc]
  · rw [one_smul] at hr
    rw [mul_one, ← a2_pf4_linear_eq opt M h13 h14 a b c]
    let N := a • polarMat a2C0 + b • polarMat a2C1 + c • polarMat (a2C2 opt) + M
    have diag : ∀ i, N i i = 0 := by intro i; simp [N, polarMat_diag, hdiag]
    have sym : ∀ i j, N i j = N j i := by
      intro i j
      have hp : ∀ f : BFun 5, polarMat f i j = polarMat f j i :=
        fun f => congr_fun (congr_fun (polarMat_transpose f) j) i
      simp only [N, Matrix.add_apply, Matrix.smul_apply, hp, hsym i j]
    exact (zmod2_eq_zero_or_one (pf4 N 0 1 3 4)).resolve_right (fun h => by
      have hl := pf4_eq_one_imp_rank_ge_4 N diag sym 0 1 3 4 h
      exact (by decide : ¬ 4 ≤ 2) (hl.trans hr))

/-- **Unified Hole #1 + Hole #2 Rank-2 Span Obstruction (`a2_no_4_rk2_span`):**
For ANY `opt : Fin 4` and ANY alternating 5×5 matrix `M₃` with `M₃ 1 3 = 0` and `M₃ 1 4 = 1`
(no fixed value of `M₃ 3 4` needed), the 4 matrices `(polarMat a2C0, polarMat a2C1, polarMat (a2C2 opt), M₃)`
CANNOT all lie in the span of ANY 4 matrices `W 0, W 1, W 2, W 3` of rank `≤ 2`.
*(100% analytic proof via `a2_rk2_mask_hyperplane`, incorporating Astra-6.3's simplification.)* -/
theorem a2_no_4_rk2_span (opt : Fin 4) (M₃ : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (hdiag₃ : ∀ i, M₃ i i = 0) (hsym₃ : ∀ i j, M₃ i j = M₃ j i)
    (h13 : M₃ 1 3 = 0) (h14 : M₃ 1 4 = 1)
    (W : Fin 4 → Matrix (Fin 5) (Fin 5) (ZMod 2))
    (hWrk : ∀ t : Fin 4, (W t).rank ≤ 2)
    (hspan : ∀ j : Fin 4,
      (match j with
       | 0 => polarMat a2C0
       | 1 => polarMat a2C1
       | 2 => polarMat (a2C2 opt)
       | 3 => M₃) ∈ Submodule.span (ZMod 2) (Set.range W)) : False := by
  classical
  let M : Fin 4 → Matrix (Fin 5) (Fin 5) (ZMod 2) := fun j =>
    match j with
    | 0 => polarMat a2C0
    | 1 => polarMat a2C1
    | 2 => polarMat (a2C2 opt)
    | 3 => M₃
  -- First, M 0, M 1, M 2, M 3 are linearly independent!
  have hMli : LinearIndependent (ZMod 2) M := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h14' := congr_fun (congr_fun hc 1) 4
    have hc3 : c 3 = 0 := by
      fin_cases opt <;>
        (simp [M, a2C0, a2C1, a2C2, a2L, polarMat, polarForm, Fin.sum_univ_four, h14] at h14'; exact h14')
    have h13' := congr_fun (congr_fun hc 1) 3
    have hc2 : c 2 = 0 := by
      fin_cases opt <;>
        (simp [M, a2C0, a2C1, a2C2, a2L, polarMat, polarForm, Fin.sum_univ_four, hc3, h13] at h13'; exact h13')
    have h03' := congr_fun (congr_fun hc 0) 3
    have hc1 : c 1 = 0 := by
      simp [M, a2C0, a2C1, polarMat, polarForm, Fin.sum_univ_four, hc2, hc3] at h03'; exact h03'
    have h02' := congr_fun (congr_fun hc 0) 2
    have hc0 : c 0 = 0 := by
      simp [M, a2C0, polarMat, polarForm, Fin.sum_univ_four, hc1, hc2, hc3] at h02'; exact h02'
    intro j; fin_cases j <;> assumption
  -- Since span M ≤ span W, finrank (span M) = 4, and finrank (span W) ≤ 4, we get span M = span W!
  have hle : Submodule.span (ZMod 2) (Set.range M) ≤ Submodule.span (ZMod 2) (Set.range W) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hspan j
  have hfinM : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M)) = 4 := by
    rw [finrank_span_eq_card hMli, Fintype.card_fin]
  have hfinW_le : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range W)) ≤ 4 := by
    calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range W))
        ≤ (Set.range W).toFinset.card := finrank_span_le_card _
      _ = Fintype.card (Set.range W) := Set.toFinset_card _
      _ ≤ Fintype.card (Fin 4) := Fintype.card_range_le W
      _ = 4 := Fintype.card_fin 4
  have hfinW : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range W)) = 4 := by
    have := Submodule.finrank_mono hle; omega
  have heq : Submodule.span (ZMod 2) (Set.range M) = Submodule.span (ZMod 2) (Set.range W) :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  let vz : Fin 4 → ZMod 2 := ![0, 1, 1 + M₃ 0 4, M₃ 0 3 + M₃ 0 1 * M₃ 3 4]
  -- Every W t lies in span M, hence W t = ∑ j, c_t j • M j, and since (W t).rank ≤ 2, vz ⬝ᵥ c_t = 0!
  have hW_mem : ∀ t : Fin 4, ∃ c : Fin 4 → ZMod 2, W t = ∑ j : Fin 4, c j • M j := by
    intro t
    have ht : W t ∈ Submodule.span (ZMod 2) (Set.range M) := by
      rw [heq]; exact Submodule.subset_span ⟨t, rfl⟩
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ZMod 2)).mp ht with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  choose cW hcW using hW_mem
  have hv_dot_cW : ∀ t : Fin 4, vz ⬝ᵥ cW t = 0 := by
    intro t
    have hr := hWrk t
    rw [hcW, Fin.sum_univ_four] at hr
    have hz := a2_rk2_mask_hyperplane opt M₃ hdiag₃ hsym₃ h13 h14 (cW t 0) (cW t 1) (cW t 2) (cW t 3) hr
    simpa [vz, dotProduct, Fin.sum_univ_four] using hz
  -- Every M j ∈ span W gives a_j such that M j = ∑ t, a_j t • W t = ∑ k, (∑ t, a_j t * cW t k) • M k
  have hM_in_W : ∀ j : Fin 4, ∃ a : Fin 4 → ZMod 2, M j = ∑ t : Fin 4, a t • W t := by
    intro j
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ZMod 2)).mp (hspan j) with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  choose aM haM using hM_in_W
  have hv0_all : ∀ j : Fin 4, vz j = 0 := by
    intro j
    have heqM : ∑ k : Fin 4, (∑ t : Fin 4, aM j t * cW t k) • M k = ∑ k : Fin 4, (if k = j then (1 : ZMod 2) else 0) • M k := by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc ∑ k : Fin 4, (∑ t : Fin 4, aM j t * cW t k) • M k
          = ∑ t : Fin 4, aM j t • (∑ k : Fin 4, cW t k • M k) := by
            simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
            exact Finset.sum_comm
        _ = ∑ t : Fin 4, aM j t • W t := Finset.sum_congr rfl fun t _ => by rw [← hcW t]
        _ = M j := (haM j).symm
    have hcoeff : ∀ k : Fin 4, ∑ t : Fin 4, aM j t * cW t k = if k = j then 1 else 0 := by
      have hsub0 : ∑ k : Fin 4, ((∑ t : Fin 4, aM j t * cW t k) - (if k = j then 1 else 0)) • M k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, heqM, sub_self]
      have hli0 := (Fintype.linearIndependent_iff.mp hMli) _ hsub0
      intro k; exact sub_eq_zero.mp (hli0 k)
    calc vz j = ∑ k : Fin 4, vz k * (if k = j then 1 else 0) := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = ∑ k : Fin 4, vz k * (∑ t : Fin 4, aM j t * cW t k) :=
          Finset.sum_congr rfl fun k _ => by rw [hcoeff k]
      _ = ∑ t : Fin 4, aM j t * (vz ⬝ᵥ cW t) := by
          simp only [dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := Finset.sum_eq_zero fun t _ => by rw [hv_dot_cW t, mul_zero]
  exact one_ne_zero (show (1 : ZMod 2) = 0 from hv0_all 1)

/-- **Strict `> 1/2` Bias of Degree-3 Product `x₀ * x₂ * Q(x)` (`biasSum_a2C0_mul_aff`):**
Whenever `Q(x) = c + w ⬝ᵥ x` depends on at least one variable outside `{x₀, x₂}`,
we have `biasSum (x₀ * x₂ * Q) = 24`, hence `2^5 < 2 * |biasSum (x₀ * x₂ * Q)|`! -/
lemma biasSum_a2C0_mul_aff (c : ZMod 2) (w : Vec 5)
    (hne : w 1 = 1 ∨ w 3 = 1 ∨ w 4 = 1) :
    (2 : ℤ) ^ 5 < 2 * |biasSum (fun x : Vec 5 => x 0 * x 2 * (c + w ⬝ᵥ x))| := by
  let f : BFun 5 := fun x => x 0 * x 2 * (c + w ⬝ᵥ x)
  have hexk : ∃ k : Fin 5, k ≠ 0 ∧ k ≠ 2 ∧ w k = 1 := by
    rcases hne with h | h | h
    · exact ⟨1, by decide, by decide, h⟩
    · exact ⟨3, by decide, by decide, h⟩
    · exact ⟨4, by decide, by decide, h⟩
  rcases hexk with ⟨k, hk0, hk2, hwk⟩
  let S₁ : Finset (Vec 5) := Finset.univ.filter (fun x : Vec 5 => x 0 = 1 ∧ x 2 = 1)
  let S₀ : Finset (Vec 5) := Finset.univ.filter (fun x : Vec 5 => ¬ (x 0 = 1 ∧ x 2 = 1))
  have hpart : biasSum f = (∑ x ∈ S₁, chi (f x)) + ∑ x ∈ S₀, chi (f x) := by
    unfold biasSum; exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  -- On S₁: involution x ↦ x + e_k flips chi(f x) to -chi(f x), so sum = 0!
  have hsum1 : ∑ x ∈ S₁, chi (f x) = 0 := by
    let τ : Vec 5 → Vec 5 := fun x => x + Pi.single k 1
    have hτ_mem : ∀ x ∈ S₁, τ x ∈ S₁ := by
      intro x hx
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp only [τ, Pi.add_apply, Pi.single_eq_of_ne hk0.symm, Pi.single_eq_of_ne hk2.symm, add_zero]
      exact hx
    have hτ_inv : ∀ x, τ (τ x) = x := fun x => by
      ext i; simp only [τ, Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
    have hτ_flip : ∀ x ∈ S₁, chi (f (τ x)) = - chi (f x) := by
      intro x hx
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hfτ : f (τ x) = f x + 1 := by
        simp only [f, τ, Pi.add_apply, Pi.single_eq_of_ne hk0.symm, Pi.single_eq_of_ne hk2.symm,
          add_zero, hx.1, hx.2, one_mul, dotProduct_add, dotProduct_single, hwk, mul_one]
        ring
      rw [hfτ, chi_add, chi_one]; ring
    have heq : ∑ x ∈ S₁, chi (f x) = ∑ x ∈ S₁, chi (f (τ x)) := by
      refine Finset.sum_bij (fun x _ => τ x) hτ_mem ?_ ?_ (fun x _ => by rw [hτ_inv x])
      · intro a _ b _ hab; rw [← hτ_inv a, ← hτ_inv b, hab]
      · intro b hb; exact ⟨τ b, hτ_mem b hb, hτ_inv b⟩
    have hneg : ∑ x ∈ S₁, chi (f (τ x)) = - ∑ x ∈ S₁, chi (f x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hτ_flip
    linarith
  -- On S₀: x 0 * x 2 = 0, so f x = 0 and chi (f x) = 1!
  have hsum0 : ∑ x ∈ S₀, chi (f x) = (S₀.card : ℤ) := by
    calc ∑ x ∈ S₀, chi (f x) = ∑ _x ∈ S₀, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
          have hmul0 : x 0 * x 2 = 0 := by
            rcases zmod2_eq_zero_or_one (x 0) with h0 | h0
            · simp [h0]
            · rcases zmod2_eq_zero_or_one (x 2) with h2 | h2
              · simp [h2]
              · exact (hx h0 h2).elim
          simp [f, hmul0, chi_zero]
      _ = (S₀.card : ℤ) := by simp
  have hcard1 : S₁.card = 8 := by
    let e : (Fin 3 → ZMod 2) → Vec 5 := fun y => ![1, y 0, 1, y 1, y 2]
    have hbij : S₁ = Finset.univ.image e := by
      ext x
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h0, h2⟩
        refine ⟨![x 1, x 3, x 4], ?_⟩
        ext i; fin_cases i <;> simp [e, h0, h2]
      · rintro ⟨y, rfl⟩; simp [e]
    have hinj : Function.Injective e := by
      intro y₁ y₂ h
      ext i; fin_cases i
      · exact congr_fun h 1
      · exact congr_fun h 3
      · exact congr_fun h 4
    rw [hbij, Finset.card_image_of_injective _ hinj]
    simp [Fintype.card_pi, ZMod.card]
  have hcard_tot : S₁.card + S₀.card = 32 := by
    have hsum := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Vec 5)))
      (p := fun x : Vec 5 => x 0 = 1 ∧ x 2 = 1) (f := fun _ => (1 : ℕ))
    simpa [S₁, S₀, Fintype.card_pi, ZMod.card] using hsum
  have hcard0 : S₀.card = 24 := by omega
  have hbias : biasSum f = 24 := by rw [hpart, hsum1, hsum0, hcard0]; norm_num
  change (2 : ℤ) ^ 5 < 2 * |biasSum f|
  rw [hbias]; norm_num

lemma a2_polarMat_match_block (opt : Fin 4) (q d : BFun 5) (hd : IsAffine d)
    (hagree : ∀ x : Vec 5, x 0 = 0 → x 2 = 0 → q x + d x = a2C3Base opt x) :
    polarMat q 1 3 = 0 ∧ polarMat q 1 4 = 1 ∧
    polarMat q 3 4 = if opt.val = 3 then 1 else 0 := by
  have hpf_eq : ∀ i j : Fin 5, i ≠ 0 → i ≠ 2 → j ≠ 0 → j ≠ 2 →
      polarMat q i j = polarMat (a2C3Base opt) i j := by
    intro i j hi0 hi2 hj0 hj2
    have hqd : polarMat (q + d) i j = polarMat q i j := by
      rw [polarMat_add, ((isAffine_iff_isQuad_polarMat_zero d).mp hd).2, Matrix.add_apply,
        Matrix.zero_apply, add_zero]
    rw [← hqd]
    simp only [polarMat, polarForm, Pi.add_apply]
    have h00 := hagree 0 rfl rfl
    have hei := hagree (Pi.single i 1) (Pi.single_eq_of_ne hi0.symm _) (Pi.single_eq_of_ne hi2.symm _)
    have hej := hagree (Pi.single j 1) (Pi.single_eq_of_ne hj0.symm _) (Pi.single_eq_of_ne hj2.symm _)
    have heij := hagree (Pi.single i 1 + Pi.single j 1)
      (by simp [Pi.single_eq_of_ne hi0.symm, Pi.single_eq_of_ne hj0.symm])
      (by simp [Pi.single_eq_of_ne hi2.symm, Pi.single_eq_of_ne hj2.symm])
    rw [heij, hei, hej, h00]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpf_eq 1 3 (by decide) (by decide) (by decide) (by decide)]
    fin_cases opt <;> simp [a2C3Base, a2L, polarMat, polarForm, zmod2_add_self]
  · rw [hpf_eq 1 4 (by decide) (by decide) (by decide) (by decide)]
    fin_cases opt <;> simp [a2C3Base, a2L, polarMat, polarForm]
  · rw [hpf_eq 3 4 (by decide) (by decide) (by decide) (by decide)]
    fin_cases opt <;> simp [a2C3Base, a2L, polarMat, polarForm, zmod2_add_self]

/-- **Hole #1 of `no_4and_a2_subproblem`:** If `a2SubMap opt f₁ f₂ 3` is quadratic, no 4-AND circuit computes it. -/
lemma no_4and_a2_hole1 (opt : Fin 4) (f₁ f₂ : BFun 5)
    (C : MCCircuit 5 4) (hC : C.computes (a2SubMap opt f₁ f₂)) (hsz : C.mcSize = 4)
    (hF3q : IsQuad (a2SubMap opt f₁ f₂ 3)) : False := by
  classical
  let F := a2SubMap opt f₁ f₂
  have hFq : ∀ j : Fin 4, IsQuad (F j) := by
    intro j; fin_cases j
    · exact a2C0_isQuad
    · exact a2C1_isQuad
    · exact a2C2_isQuad opt
    · exact hF3q
  have hout : outDim F = 4 := by
    have hli : LinearIndependent (ZMod 2) (fun j : Fin 4 => polarMat (F j)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum_pm : polarMat (∑ j : Fin 4, c j • F j) = 0 := by
        have h1 : polarMatLin 5 (∑ j : Fin 4, c j • F j) = ∑ j : Fin 4, c j • polarMat (F j) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
        exact h1.trans hc
      have hsum_q : IsQuad (∑ j : Fin 4, c j • F j) :=
        Submodule.sum_mem (quadSubmodule 5) fun j _ => Submodule.smul_mem _ _ (hFq j)
      have haff : IsAffine (∑ j : Fin 4, c j • F j) :=
        (isAffine_iff_isQuad_polarMat_zero _).mpr ⟨hsum_q, hsum_pm⟩
      have hc0 := a2SubMap_indep_mod_affine opt f₁ f₂ c haff
      intro j; exact congr_fun hc0 j
    unfold outDim
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hqmc : HasDepth1QMC F 4 := by
    have := zero_slack_rigidity hFq C hC (by omega)
    rwa [hout] at this
  rw [hasDepth1QMC_iff_polarMat_span hFq] at hqmc
  rcases hqmc with ⟨u, v, huv⟩
  have hblk := a2_polarMat_match_block opt (F 3) 0 ⟨0, 0, fun _ => by simp⟩ (fun x hx0 hx2 => by
    simp [F, a2SubMap, hx0, hx2])
  exact a2_no_4_rk2_span opt (polarMat (F 3)) (polarMat_diag (F 3))
    (fun i j => congr_fun (congr_fun (polarMat_transpose (F 3)) j) i)
    hblk.1 hblk.2.1 (fun t => wedgeMat (u t) (v t))
    (fun t => wedgeMat_rank_le_two (u t) (v t))
    (fun j => by
      fin_cases j
      · exact huv 0
      · exact huv 1
      · exact huv 2
      · exact huv 3)

/-- **Hole #2 of `no_4and_a2_subproblem`:** If `a2SubMap opt f₁ f₂ 3` is non-quadratic, no 4-AND circuit computes it. -/
lemma no_4and_a2_hole2 (opt : Fin 4) (f₁ f₂ : BFun 5)
    (C : MCCircuit 5 4) (hC : C.computes (a2SubMap opt f₁ f₂)) (hsz : C.mcSize = 4)
    (hF3q : ¬ IsQuad (a2SubMap opt f₁ f₂ 3)) : False := by
  classical
  let F := a2SubMap opt f₁ f₂
  let D := affineSubmodule 5
  let Q := quadSubmodule 5
  let S := wireSpan C.program C.mcSize
  let π := D.mkQ
  let h : Fin 4 → BFun 5 := fun t => C.program.gateFun ⟨t.val, by omega⟩
  have hF_in_S : ∀ j : Fin 4, F j ∈ S := by
    intro j
    have heq : F j = fun x => (C.outputs j).eval (C.program.allWires x) :=
      funext fun x => (hC x j).symm
    rw [heq]; exact affine_eval_mem_wireSpan C.program (C.outputs j)
  let A := D ⊔ Submodule.span (ZMod 2) (Set.range F)
  have hA_le_S : A ≤ S := sup_le le_sup_left (Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩; exact hF_in_S j))
  have hπF_li : LinearIndependent (ZMod 2) (fun j : Fin 4 => π (F j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : π (∑ j : Fin 4, c j • F j) = 0 := by rw [map_sum]; simp_rw [map_smul]; exact hc
    have hmem : (∑ j : Fin 4, c j • F j) ∈ D := (Submodule.Quotient.mk_eq_zero D).mp hc'
    have hc0 := a2SubMap_indep_mod_affine opt f₁ f₂ c hmem
    intro j; exact congr_fun hc0 j
  have hmapA : Submodule.map π A = Submodule.span (ZMod 2) (Set.range fun j : Fin 4 => π (F j)) := by
    dsimp only [A]; rw [Submodule.map_sup, Submodule.map_span]
    have hD0 : Submodule.map π D = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨d, hd, rfl⟩; exact (Submodule.Quotient.mk_eq_zero D).mpr hd
    rw [hD0, bot_sup_eq, ← Set.range_comp]; rfl
  have hmapS : Submodule.map π S = Submodule.span (ZMod 2) (Set.range fun t : Fin 4 => π (h t)) := by
    dsimp only [S, wireSpan]; rw [Submodule.map_sup, Submodule.map_span]
    have hD0 : Submodule.map π D = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨d, hd, rfl⟩; exact (Submodule.Quotient.mk_eq_zero D).mpr hd
    rw [hD0, bot_sup_eq]
    congr 1; ext y; constructor
    · rintro ⟨_, ⟨i, _, rfl⟩, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨h t, ⟨⟨t.val, by omega⟩, by omega, rfl⟩, rfl⟩
  have hmap_eq : Submodule.map π A = Submodule.map π S := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono hA_le_S) ?_
    have h1 : Module.finrank (ZMod 2) (Submodule.map π A) = 4 := by
      rw [hmapA, finrank_span_eq_card hπF_li, Fintype.card_fin]
    have h2 : Module.finrank (ZMod 2) (Submodule.map π S) ≤ 4 := by
      rw [hmapS]
      calc Module.finrank (ZMod 2) _
          ≤ (Set.range fun t : Fin 4 => π (h t)).toFinset.card := finrank_span_le_card _
        _ = Fintype.card (Set.range fun t : Fin 4 => π (h t)) := Set.toFinset_card _
        _ ≤ Fintype.card (Fin 4) := Fintype.card_range_le _
        _ = 4 := Fintype.card_fin 4
    have hmono := Submodule.finrank_mono (Submodule.map_mono (f := π) hA_le_S)
    omega
  have hS_eq_A : S = A := by
    refine le_antisymm ?_ hA_le_S
    intro g hg
    have hπg : π g ∈ Submodule.map π A := by rw [hmap_eq]; exact Submodule.mem_map_of_mem hg
    rcases hπg with ⟨a, ha, hpa⟩
    have hdiff : g + a ∈ D := by
      have := (Submodule.Quotient.eq D).mp hpa.symm
      have hsub : g - a = g + a := by ext x; exact zmod2_sub (g x) (a x)
      rwa [hsub] at this
    have heq : g = (g + a) + a := by ext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
    rw [heq]; exact Submodule.add_mem A (Submodule.mem_sup_left hdiff) ha
  -- π (h 0), π (h 1), π (h 2), π (h 3) are linearly independent!
  have hπh_li : LinearIndependent (ZMod 2) (fun t : Fin 4 => π (h t)) := by
    let φ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (BFun 5 ⧸ D) :=
      Fintype.linearCombination (ZMod 2) (fun t : Fin 4 => π (h t))
    have hrng : LinearMap.range φ = Submodule.span (ZMod 2) (Set.range fun t : Fin 4 => π (h t)) :=
      Fintype.range_linearCombination (ZMod 2) (fun t : Fin 4 => π (h t))
    have hfin_rng : Module.finrank (ZMod 2) (LinearMap.range φ) = 4 := by
      rw [hrng, ← hmapS, ← hmap_eq, hmapA, finrank_span_eq_card hπF_li, Fintype.card_fin]
    have hfin_dom : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by simp
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hker0 : Module.finrank (ZMod 2) (LinearMap.ker φ) = 0 := by omega
    have hker_bot : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.mp hker0
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : c ∈ LinearMap.ker φ := by
      simpa [φ, LinearMap.mem_ker, Fintype.linearCombination_apply] using hc
    rw [hker_bot, Submodule.mem_bot] at hmem
    intro t; exact congr_fun hmem t
  -- Every g ∈ S can be written as d + c₀•a2C0 + c₁•a2C1 + c₂•a2C2 opt + c₃•F 3!
  have hS_decomp : ∀ g ∈ S, ∃ (d : BFun 5) (c₀ c₁ c₂ c₃ : ZMod 2),
      IsAffine d ∧ g = d + c₀ • a2C0 + c₁ • a2C1 + c₂ • a2C2 opt + c₃ • F 3 := by
    intro g hg
    rw [hS_eq_A, Submodule.mem_sup] at hg
    rcases hg with ⟨d, hd, u, hu, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    rcases hu with ⟨c, rfl⟩
    refine ⟨d, c 0, c 1, c 2, c 3, hd, ?_⟩
    ext x; simp [Fin.sum_univ_four, F, a2SubMap]; ring
  -- S ∩ Q = D ⊔ span {a2C0, a2C1, a2C2 opt}!
  let A₃ : Submodule (ZMod 2) (BFun 5) := D ⊔ Submodule.span (ZMod 2) ({a2C0, a2C1, a2C2 opt} : Set (BFun 5))
  have hA₃_quad : ∀ g ∈ A₃, IsQuad g := by
    intro g hg
    have hleQ : A₃ ≤ Q := sup_le (fun _ hd => isQuad_of_isAffine hd) (Submodule.span_le.mpr (by
      rintro f (rfl | rfl | rfl)
      · exact a2C0_isQuad
      · exact a2C1_isQuad
      · exact a2C2_isQuad opt))
    exact hleQ hg
  have hSQ_eq : ∀ g ∈ S, IsQuad g → ∃ (d : BFun 5) (c₀ c₁ c₂ : ZMod 2),
      IsAffine d ∧ g = d + c₀ • a2C0 + c₁ • a2C1 + c₂ • a2C2 opt := by
    intro g hg hgq
    rcases hS_decomp g hg with ⟨d, c₀, c₁, c₂, c₃, hd, rfl⟩
    have hc3 : c₃ = 0 := by
      rcases zmod2_eq_zero_or_one c₃ with rfl | rfl
      · rfl
      · exfalso; apply hF3q
        have heq : F 3 = (d + c₀ • a2C0 + c₁ • a2C1 + c₂ • a2C2 opt + (1 : ZMod 2) • F 3) +
            (d + c₀ • a2C0 + c₁ • a2C1 + c₂ • a2C2 opt) := by
          ext x; simp only [Pi.add_apply, one_smul]
          have hz := zmod2_add_self (d x + (c₀ • a2C0) x + (c₁ • a2C1) x + (c₂ • a2C2 opt) x)
          calc F 3 x = 0 + F 3 x := (zero_add _).symm
            _ = _ := by rw [← hz]; ring
        show IsQuad (F 3); rw [heq]
        exact isQuad_add hgq (isQuad_add (isQuad_add (isQuad_add (isQuad_of_isAffine hd)
          (isQuad_smul c₀ a2C0_isQuad)) (isQuad_smul c₁ a2C1_isQuad)) (isQuad_smul c₂ (a2C2_isQuad opt)))
    refine ⟨d, c₀, c₁, c₂, hd, ?_⟩; simp [hc3]
  -- Any g ∈ S ∩ Q with quadRank g ≤ 2 must lie in D ⊔ span {a2C0}!
  have hSQ_rk2 : ∀ g ∈ S, IsQuad g → quadRank g ≤ 2 →
      ∃ (α : ZMod 2) (d : BFun 5), IsAffine d ∧ g = α • a2C0 + d := by
    intro g hg hgq hrk
    rcases hSQ_eq g hg hgq with ⟨d, c₀, c₁, c₂, hd, rfl⟩
    have hrk' : quadRank (c₀ • a2C0 + c₁ • a2C1 + c₂ • a2C2 opt) ≤ 2 := by
      have heq : d + c₀ • a2C0 + c₁ • a2C1 + c₂ • a2C2 opt =
          (c₀ • a2C0 + c₁ • a2C1 + c₂ • a2C2 opt) + d := by ext x; simp only [Pi.add_apply]; ring
      rw [heq, quadRank_add_affine _ d hd] at hrk; exact hrk
    have ⟨hc1, hc2⟩ := a2_span3_rk2_eq opt c₀ c₁ c₂ hrk'
    refine ⟨c₀, d, hd, ?_⟩
    ext x; simp [hc1, hc2]; ring
  -- Helper: wireSpan at step k ≤ S, and explicit descriptions of wireSpan 0, 1, 2, 3!
  have hws_le_S : ∀ k ≤ 4, wireSpan C.program k ≤ S := by
    intro k hk
    refine sup_le le_sup_left (le_trans (Submodule.span_mono ?_) le_sup_right)
    rintro f ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  have hh_in_S : ∀ t : Fin 4, h t ∈ S := fun t =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨⟨t.val, by omega⟩, by omega, rfl⟩)
  -- Step 4: h 0 = a2C0 + m (with IsAffine m)!
  have hL0_aff : IsAffine (C.program.gateLhs ⟨0, by omega⟩) := by
    have hmem := gateLhs_mem_wireSpan C.program ⟨0, by omega⟩
    have hws0 : wireSpan C.program 0 = D := by
      unfold wireSpan; simp [D]
    rwa [hws0] at hmem
  have hR0_aff : IsAffine (C.program.gateRhs ⟨0, by omega⟩) := by
    have hmem := gateRhs_mem_wireSpan C.program ⟨0, by omega⟩
    have hws0 : wireSpan C.program 0 = D := by
      unfold wireSpan; simp [D]
    rwa [hws0] at hmem
  have hh0_eq_mul : h 0 = C.program.gateLhs ⟨0, by omega⟩ * C.program.gateRhs ⟨0, by omega⟩ :=
    C.program.gateFun_eq_mul ⟨0, by omega⟩
  have hh0_quad : IsQuad (h 0) := by
    rw [hh0_eq_mul]
    rcases hL0_aff with ⟨c₁, u₁, h1⟩; rcases hR0_aff with ⟨c₂, u₂, h2⟩
    have : C.program.gateLhs ⟨0, by omega⟩ * C.program.gateRhs ⟨0, by omega⟩ =
        fun x => (c₁ + u₁ ⬝ᵥ x) * (c₂ + u₂ ⬝ᵥ x) := by ext x; simp [Pi.mul_apply, h1 x, h2 x]
    rw [this]
    exact isQuad_aff_mul c₁ c₂ u₁ u₂
  have hh0_rk : quadRank (h 0) ≤ 2 := by
    rw [hh0_eq_mul]; exact quadRank_aff_mul_le_two hL0_aff hR0_aff
  rcases hSQ_rk2 (h 0) (hh_in_S 0) hh0_quad hh0_rk with ⟨α₀, m₀, hm₀, hh0_form⟩
  have hα₀ : α₀ = 1 := by
    rcases zmod2_eq_zero_or_one α₀ with rfl | rfl
    · exfalso
      have h0aff : h 0 ∈ D := by rw [hh0_form, zero_smul, zero_add]; exact hm₀
      have hπ0 : π (h 0) = 0 := (Submodule.Quotient.mk_eq_zero D).mpr h0aff
      have := hπh_li.ne_zero 0
      exact this hπ0
    · rfl
  have hh0 : h 0 = a2C0 + m₀ := by rw [hh0_form, hα₀, one_smul]
  -- Helper: membership in wireSpan 1, 2, 3
  have hws1_decomp : ∀ g ∈ wireSpan C.program 1, ∃ (α : ZMod 2) (d : BFun 5),
      IsAffine d ∧ g = α • h 0 + d := by
    intro g hg
    rw [wireSpan, Submodule.mem_sup] at hg
    rcases hg with ⟨d, hd, u, hu, rfl⟩
    have hset : {f : BFun 5 | ∃ i : Fin C.mcSize, i.val < 1 ∧ f = C.program.gateFun i} = {h 0} := by
      ext f; constructor
      · rintro ⟨i, hi, rfl⟩
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi0]; rfl
      · rintro rfl; exact ⟨⟨0, by omega⟩, by simp, rfl⟩
    rw [hset, Submodule.mem_span_singleton] at hu
    rcases hu with ⟨α, rfl⟩
    exact ⟨α, d, hd, by ext x; simp only [Pi.add_apply]; ring⟩
  -- Step 5: h 1 is NON-QUADRATIC!
  have hh1_eq_mul : h 1 = C.program.gateLhs ⟨1, by omega⟩ * C.program.gateRhs ⟨1, by omega⟩ :=
    C.program.gateFun_eq_mul ⟨1, by omega⟩
  rcases hws1_decomp _ (gateLhs_mem_wireSpan C.program ⟨1, by omega⟩) with ⟨α₁, P₁, hP₁, hL1⟩
  rcases hws1_decomp _ (gateRhs_mem_wireSpan C.program ⟨1, by omega⟩) with ⟨β₁, Q₁, hQ₁, hR1⟩
  have hL1_q : IsQuad (C.program.gateLhs ⟨1, by omega⟩) := by
    rw [hL1]; exact isQuad_add (isQuad_smul α₁ hh0_quad) (isQuad_of_isAffine hP₁)
  have hR1_q : IsQuad (C.program.gateRhs ⟨1, by omega⟩) := by
    rw [hR1]; exact isQuad_add (isQuad_smul β₁ hh0_quad) (isQuad_of_isAffine hQ₁)
  have hh1_not_quad : ¬ IsQuad (h 1) := by
    intro hh1q
    have hdeg := deg2_product_polar_rank_le_2 hL1_q hR1_q (by rwa [← hh1_eq_mul])
    rcases hdeg with ⟨a, b, hrk⟩
    rw [← hh1_eq_mul] at hrk
    set g := h 1 + a • C.program.gateLhs ⟨1, by omega⟩ + b • C.program.gateRhs ⟨1, by omega⟩
    have hgS : g ∈ S := Submodule.add_mem S
      (Submodule.add_mem S (hh_in_S 1)
        (Submodule.smul_mem S a (hws_le_S 1 (by omega) (gateLhs_mem_wireSpan C.program ⟨1, by omega⟩))))
      (Submodule.smul_mem S b (hws_le_S 1 (by omega) (gateRhs_mem_wireSpan C.program ⟨1, by omega⟩)))
    have hgQ : IsQuad g := isQuad_add (isQuad_add hh1q (isQuad_smul a hL1_q)) (isQuad_smul b hR1_q)
    rcases hSQ_rk2 g hgS hgQ hrk with ⟨γ, d, hd, hgeq⟩
    -- Hence π (h 1) is a multiple of π (h 0), contradicting hπh_li!
    have hlin_dep : (a * α₁ + b * β₁ + γ) • π (h 0) + (1 : ZMod 2) • π (h 1) = 0 := by
      have hcomb : (a * α₁ + b * β₁ + γ) • h 0 + (1 : ZMod 2) • h 1 ∈ D := by
        have heqD : (a * α₁ + b * β₁ + γ) • h 0 + (1 : ZMod 2) • h 1 =
            d + a • P₁ + b • Q₁ + γ • m₀ := by
          ext x
          have h2 : (2 : ZMod 2) = 0 := rfl
          have hg' := congr_fun hgeq x
          have h0' := congr_fun hh0 x
          simp only [g, hL1, hR1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_smul] at hg' h0' ⊢
          have hGR : (h 1 x + a * (α₁ * h 0 x + P₁ x) + b * (β₁ * h 0 x + Q₁ x)) + (γ * a2C0 x + d x) = 0 := by
            rw [hg', zmod2_add_self]
          refine zmod2_eq_of_add_eq_zero ?_
          rw [← hGR, h0']; ring_nf; simp [h2]
        rw [heqD]
        exact Submodule.add_mem D (Submodule.add_mem D (Submodule.add_mem D hd
          (Submodule.smul_mem D a hP₁)) (Submodule.smul_mem D b hQ₁)) (Submodule.smul_mem D γ hm₀)
      have hπ0 := (Submodule.Quotient.mk_eq_zero D).mpr hcomb
      simpa [π, map_add, map_smul] using hπ0
    have hc0 := (Fintype.linearIndependent_iff.mp hπh_li)
      ![a * α₁ + b * β₁ + γ, 1, 0, 0]
      (by simpa [Fin.sum_univ_four] using hlin_dep) 1
    simp at hc0
  -- Step 6: Canonical form h 1 = (h 0 + P) * Q = a2C0 * Q + qstar with quadRank qstar ≤ 2 and strict bias!
  have hcanon : ∃ (P Q : BFun 5), IsAffine P ∧ IsAffine Q ∧ h 1 = (h 0 + P) * Q := by
    rcases zmod2_eq_zero_or_one α₁ with rfl | rfl <;> rcases zmod2_eq_zero_or_one β₁ with rfl | rfl
    · exfalso; apply hh1_not_quad
      rw [hh1_eq_mul, hL1, hR1]; simp only [zero_smul, zero_add]
      rcases hP₁ with ⟨c₁, u₁, h1⟩; rcases hQ₁ with ⟨c₂, u₂, h2⟩
      have : P₁ * Q₁ = fun x => (c₁ + u₁ ⬝ᵥ x) * (c₂ + u₂ ⬝ᵥ x) := by ext x; simp [Pi.mul_apply, h1 x, h2 x]
      rw [this]; exact isQuad_aff_mul c₁ c₂ u₁ u₂
    · refine ⟨Q₁, P₁, hQ₁, hP₁, ?_⟩
      rw [hh1_eq_mul, hL1, hR1]; ext x; simp [Pi.mul_apply, mul_comm]
    · refine ⟨P₁, Q₁, hP₁, hQ₁, ?_⟩
      rw [hh1_eq_mul, hL1, hR1]; ext x; simp [Pi.mul_apply]
    · refine ⟨P₁, (fun _ => 1) + P₁ + Q₁, hP₁,
        Submodule.add_mem D (Submodule.add_mem D ⟨1, 0, fun _ => by simp⟩ hP₁) hQ₁, ?_⟩
      rw [hh1_eq_mul, hL1, hR1]
      ext x; simp only [Pi.mul_apply, Pi.add_apply, one_smul]
      have : ∀ a b c : ZMod 2, (a + b) * (a + c) = (a + b) * (1 + b + c) := by
        intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
      exact this (h 0 x) (P₁ x) (Q₁ x)
  rcases hcanon with ⟨P, Qaff, hPaff, hQaff, hh1_PQ⟩
  let qstar : BFun 5 := (m₀ + P) * Qaff
  have hqstar_quad : IsQuad qstar := by
    have hmP : IsAffine (m₀ + P) := Submodule.add_mem D hm₀ hPaff
    rcases hmP with ⟨c₁, u₁, h1⟩; rcases hQaff with ⟨c₂, u₂, h2⟩
    have : qstar = fun x => (c₁ + u₁ ⬝ᵥ x) * (c₂ + u₂ ⬝ᵥ x) := by
      ext x; simp [qstar, Pi.mul_apply, h1 x, h2 x]
    rw [this]; exact isQuad_aff_mul c₁ c₂ u₁ u₂
  have hqstar_rk : quadRank qstar ≤ 2 :=
    quadRank_aff_mul_le_two (Submodule.add_mem D hm₀ hPaff) hQaff
  have hh1_decomp : h 1 = a2C0 * Qaff + qstar := by
    ext x; rw [hh1_PQ, hh0]; simp only [qstar, Pi.mul_apply, Pi.add_apply]; ring
  have hbias : (2 : ℤ) ^ 5 < 2 * |biasSum (h 1 + qstar)| := by
    have hhq : h 1 + qstar = a2C0 * Qaff := by
      ext x; rw [hh1_decomp]; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
    rw [hhq]
    rcases hQaff with ⟨cQ, wQ, hQeq⟩
    have hne : wQ 1 = 1 ∨ wQ 3 = 1 ∨ wQ 4 = 1 := by
      by_contra hall
      push Not at hall
      have hw1 : wQ 1 = 0 := by rcases zmod2_eq_zero_or_one (wQ 1) with h | h; exact h; exact (hall.1 h).elim
      have hw3 : wQ 3 = 0 := by rcases zmod2_eq_zero_or_one (wQ 3) with h | h; exact h; exact (hall.2.1 h).elim
      have hw4 : wQ 4 = 0 := by rcases zmod2_eq_zero_or_one (wQ 4) with h | h; exact h; exact (hall.2.2 h).elim
      have hq : IsQuad (a2C0 * Qaff) := by
        have : a2C0 * Qaff = (cQ + wQ 0 + wQ 2) • a2C0 := by
          ext x; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, a2C0, hQeq x,
            dotProduct, Fin.sum_univ_five, hw1, hw3, hw4, zero_mul, add_zero]
          have h0 := zmod2_mul_self (x 0); have h2 := zmod2_mul_self (x 2)
          calc x 0 * x 2 * (cQ + (wQ 0 * x 0 + wQ 2 * x 2))
              = cQ * (x 0 * x 2) + wQ 0 * ((x 0 * x 0) * x 2) + wQ 2 * (x 0 * (x 2 * x 2)) := by ring
            _ = cQ * (x 0 * x 2) + wQ 0 * (x 0 * x 2) + wQ 2 * (x 0 * x 2) := by rw [h0, h2]
            _ = (cQ + wQ 0 + wQ 2) * (x 0 * x 2) := by ring
        rw [this]; exact isQuad_smul _ a2C0_isQuad
      apply hh1_not_quad
      rw [hh1_decomp]; exact isQuad_add hq hqstar_quad
    have heq : a2C0 * Qaff = fun x => x 0 * x 2 * (cQ + wQ ⬝ᵥ x) := by
      ext x; simp [Pi.mul_apply, a2C0, hQeq x]
    rw [heq]; exact biasSum_a2C0_mul_aff cQ wQ hne
  -- Every g ∈ S is either quadratic OR g + h 1 is quadratic!
  have hS_or_h1 : ∀ g ∈ S, IsQuad g ∨ IsQuad (g + h 1) := by
    intro g hg
    rcases hS_decomp g hg with ⟨dg, c0g, c1g, c2g, c3g, hdg, rfl⟩
    rcases hS_decomp (h 1) (hh_in_S 1) with ⟨dh, c0h, c1h, c2h, c3h, hdh, hh1d⟩
    have hc3h : c3h = 1 := by
      rcases zmod2_eq_zero_or_one c3h with rfl | rfl
      · exfalso; apply hh1_not_quad; rw [hh1d]; simp only [zero_smul, add_zero]
        exact isQuad_add (isQuad_add (isQuad_add (isQuad_of_isAffine hdh)
          (isQuad_smul c0h a2C0_isQuad)) (isQuad_smul c1h a2C1_isQuad))
          (isQuad_smul c2h (a2C2_isQuad opt))
      · rfl
    rcases zmod2_eq_zero_or_one c3g with rfl | rfl
    · left; simp only [zero_smul, add_zero]
      exact isQuad_add (isQuad_add (isQuad_add (isQuad_of_isAffine hdg)
        (isQuad_smul c0g a2C0_isQuad)) (isQuad_smul c1g a2C1_isQuad))
        (isQuad_smul c2g (a2C2_isQuad opt))
    · right
      have heq : (dg + c0g • a2C0 + c1g • a2C1 + c2g • a2C2 opt + (1 : ZMod 2) • F 3) + h 1 =
          (dg + dh) + (c0g + c0h) • a2C0 + (c1g + c1h) • a2C1 + (c2g + c2h) • a2C2 opt := by
        rw [hh1d, hc3h]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_smul]
        have hz := zmod2_add_self (F 3 x)
        calc dg x + c0g * a2C0 x + c1g * a2C1 x + c2g * a2C2 opt x + F 3 x +
              (dh x + c0h * a2C0 x + c1h * a2C1 x + c2h * a2C2 opt x + F 3 x)
            = dg x + dh x + (c0g + c0h) * a2C0 x + (c1g + c1h) * a2C1 x + (c2g + c2h) * a2C2 opt x +
              (F 3 x + F 3 x) := by ring
          _ = _ := by rw [hz, add_zero]
      rw [heq]
      exact isQuad_add (isQuad_add (isQuad_add (isQuad_of_isAffine (Submodule.add_mem D hdg hdh))
        (isQuad_smul _ a2C0_isQuad)) (isQuad_smul _ a2C1_isQuad)) (isQuad_smul _ (a2C2_isQuad opt))
  -- Step 7 (Gate 2): h 2 cannot use h 1, cannot be quadratic, so q₂ := h 2 + h 1 ∈ S ∩ Q and collides!
  have hws2_decomp : ∀ g ∈ wireSpan C.program 2, ∃ (α β : ZMod 2) (d : BFun 5),
      IsAffine d ∧ g = α • h 1 + β • h 0 + d := by
    intro g hg
    rw [wireSpan, Submodule.mem_sup] at hg
    rcases hg with ⟨d, hd, u, hu, rfl⟩
    have hset : {f : BFun 5 | ∃ i : Fin C.mcSize, i.val < 2 ∧ f = C.program.gateFun i} =
        Set.range (fun t : Fin 2 => h ⟨t.val, by omega⟩) := by
      ext f; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨⟨t.val, by omega⟩, t.isLt, rfl⟩
    rw [hset, Submodule.mem_span_range_iff_exists_fun] at hu
    rcases hu with ⟨c, rfl⟩
    refine ⟨c 1, c 0, d, hd, ?_⟩
    ext x; simp [Fin.sum_univ_two]; ring
  have hh2_eq_mul : h 2 = C.program.gateLhs ⟨2, by omega⟩ * C.program.gateRhs ⟨2, by omega⟩ :=
    C.program.gateFun_eq_mul ⟨2, by omega⟩
  rcases hws2_decomp _ (gateLhs_mem_wireSpan C.program ⟨2, by omega⟩) with ⟨α₂, γ₂L, d₂L, hd₂L, hL2⟩
  rcases hws2_decomp _ (gateRhs_mem_wireSpan C.program ⟨2, by omega⟩) with ⟨β₂, γ₂R, d₂R, hd₂R, hR2⟩
  have hαβ₂_zero : α₂ = 0 ∧ β₂ = 0 := by
    by_contra hne
    have hne' : α₂ ≠ 0 ∨ β₂ ≠ 0 := by tauto
    have hγ₂ : ∃ δ : ZMod 2, IsQuad (h 2 + δ • h 1) := by
      rcases hS_or_h1 (h 2) (hh_in_S 2) with hq | hq
      · exact ⟨0, by simpa using hq⟩
      · exact ⟨1, by simpa using hq⟩
    rcases hγ₂ with ⟨δ₂, hδ₂q⟩
    let P₂ := γ₂L • h 0 + d₂L
    let Q₂ := γ₂R • h 0 + d₂R
    have hP₂q : IsQuad P₂ := isQuad_add (isQuad_smul _ hh0_quad) (isQuad_of_isAffine hd₂L)
    have hQ₂q : IsQuad Q₂ := isQuad_add (isQuad_smul _ hh0_quad) (isQuad_of_isAffine hd₂R)
    have hh0P_q : IsQuad (h 0 + P) := isQuad_add hh0_quad (isQuad_of_isAffine hPaff)
    have hnest_q : IsQuad ((α₂ • ((h 0 + P) * Qaff) + P₂) * (β₂ • ((h 0 + P) * Qaff) + Q₂) +
        δ₂ • ((h 0 + P) * Qaff)) := by
      have : (α₂ • ((h 0 + P) * Qaff) + P₂) * (β₂ • ((h 0 + P) * Qaff) + Q₂) +
          δ₂ • ((h 0 + P) * Qaff) = h 2 + δ₂ • h 1 := by
        rw [← hh1_PQ, hh2_eq_mul, hL2, hR2]; ext x; simp [P₂, Q₂]; ring
      rwa [this]
    rcases nested_depth2_all_variants hh0P_q (isQuad_of_isAffine hQaff) hP₂q hQ₂q α₂ β₂ δ₂ hne' hnest_q with
      ⟨c₁, c₂, c₃, c₄, hrk⟩
    have heq_expr : (α₂ • ((h 0 + P) * Qaff) + P₂) * (β₂ • ((h 0 + P) * Qaff) + Q₂) +
        δ₂ • ((h 0 + P) * Qaff) = h 2 + δ₂ • h 1 := by
      rw [← hh1_PQ, hh2_eq_mul, hL2, hR2]; ext x; simp [P₂, Q₂]; ring
    rw [heq_expr] at hrk
    set g := h 2 + δ₂ • h 1 + c₁ • (h 0 + P) + c₂ • Qaff + c₃ • P₂ + c₄ • Q₂
    have hgS : g ∈ S := by
      have hP₂S : P₂ ∈ S := Submodule.add_mem S (Submodule.smul_mem S _ (hh_in_S 0)) (Submodule.mem_sup_left hd₂L)
      have hQ₂S : Q₂ ∈ S := Submodule.add_mem S (Submodule.smul_mem S _ (hh_in_S 0)) (Submodule.mem_sup_left hd₂R)
      exact Submodule.add_mem S (Submodule.add_mem S (Submodule.add_mem S (Submodule.add_mem S
        (Submodule.add_mem S (hh_in_S 2) (Submodule.smul_mem S _ (hh_in_S 1)))
        (Submodule.smul_mem S _ (Submodule.add_mem S (hh_in_S 0) (Submodule.mem_sup_left hPaff))))
        (Submodule.smul_mem S _ (Submodule.mem_sup_left hQaff)))
        (Submodule.smul_mem S _ hP₂S)) (Submodule.smul_mem S _ hQ₂S)
    have hgQ : IsQuad g :=
      isQuad_add (isQuad_add (isQuad_add (isQuad_add hδ₂q (isQuad_smul _ hh0P_q))
        (isQuad_smul _ (isQuad_of_isAffine hQaff))) (isQuad_smul _ hP₂q)) (isQuad_smul _ hQ₂q)
    rcases hSQ_rk2 g hgS hgQ hrk with ⟨κ, dκ, hdκ, hgeq⟩
    -- g = κ • a2C0 + dκ = κ • h 0 + (dκ + κ • m₀), so h 2 ∈ D ⊔ span{h 0, h 1}, contradicting hπh_li!
    have hcomb_mem : (c₁ + c₃ * γ₂L + c₄ * γ₂R + κ) • h 0 + δ₂ • h 1 + (1 : ZMod 2) • h 2 ∈ D := by
      have heqD : (c₁ + c₃ * γ₂L + c₄ * γ₂R + κ) • h 0 + δ₂ • h 1 + (1 : ZMod 2) • h 2 =
          dκ + κ • m₀ + c₁ • P + c₂ • Qaff + c₃ • d₂L + c₄ • d₂R := by
        ext x
        have h2 : (2 : ZMod 2) = 0 := rfl
        have hgx := congr_fun hgeq x
        have h0x := congr_fun hh0 x
        simp only [g, P₂, Q₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_smul] at hgx h0x ⊢
        have hGR : (h 2 x + δ₂ * h 1 x + c₁ * (h 0 x + P x) + c₂ * Qaff x +
            c₃ * (γ₂L * h 0 x + d₂L x) + c₄ * (γ₂R * h 0 x + d₂R x)) + (κ * a2C0 x + dκ x) = 0 := by
          rw [hgx, zmod2_add_self]
        refine zmod2_eq_of_add_eq_zero ?_
        rw [← hGR, h0x]; ring_nf; simp [h2]
      rw [heqD]
      exact Submodule.add_mem D (Submodule.add_mem D (Submodule.add_mem D (Submodule.add_mem D
        (Submodule.add_mem D hdκ (Submodule.smul_mem D _ hm₀)) (Submodule.smul_mem D _ hPaff))
        (Submodule.smul_mem D _ hQaff)) (Submodule.smul_mem D _ hd₂L)) (Submodule.smul_mem D _ hd₂R)
    have hπ0 := (Submodule.Quotient.mk_eq_zero D).mpr hcomb_mem
    have hdep := (Fintype.linearIndependent_iff.mp hπh_li)
      ![c₁ + c₃ * γ₂L + c₄ * γ₂R + κ, δ₂, 1, 0]
      (by simpa [π, map_add, map_smul, Fin.sum_univ_four] using hπ0) 2
    simp at hdep
  have hL2' : C.program.gateLhs ⟨2, by omega⟩ = γ₂L • h 0 + d₂L := by
    rw [hL2, hαβ₂_zero.1, zero_smul, zero_add]
  have hR2' : C.program.gateRhs ⟨2, by omega⟩ = γ₂R • h 0 + d₂R := by
    rw [hR2, hαβ₂_zero.2, zero_smul, zero_add]
  have hL2_q : IsQuad (C.program.gateLhs ⟨2, by omega⟩) := by
    rw [hL2']; exact isQuad_add (isQuad_smul _ hh0_quad) (isQuad_of_isAffine hd₂L)
  have hR2_q : IsQuad (C.program.gateRhs ⟨2, by omega⟩) := by
    rw [hR2']; exact isQuad_add (isQuad_smul _ hh0_quad) (isQuad_of_isAffine hd₂R)
  have hh2_not_quad : ¬ IsQuad (h 2) := by
    intro hh2q
    rcases deg2_product_polar_rank_le_2 hL2_q hR2_q (by rwa [← hh2_eq_mul]) with ⟨a, b, hrk⟩
    rw [← hh2_eq_mul] at hrk
    set g := h 2 + a • C.program.gateLhs ⟨2, by omega⟩ + b • C.program.gateRhs ⟨2, by omega⟩
    have hgS : g ∈ S := Submodule.add_mem S (Submodule.add_mem S (hh_in_S 2)
      (Submodule.smul_mem S _ (hws_le_S 2 (by omega) (gateLhs_mem_wireSpan C.program ⟨2, by omega⟩))))
      (Submodule.smul_mem S _ (hws_le_S 2 (by omega) (gateRhs_mem_wireSpan C.program ⟨2, by omega⟩)))
    have hgQ : IsQuad g := isQuad_add (isQuad_add hh2q (isQuad_smul _ hL2_q)) (isQuad_smul _ hR2_q)
    rcases hSQ_rk2 g hgS hgQ hrk with ⟨κ, dκ, hdκ, hgeq⟩
    have hcomb : (a * γ₂L + b * γ₂R + κ) • h 0 + (1 : ZMod 2) • h 2 ∈ D := by
      have heqD : (a * γ₂L + b * γ₂R + κ) • h 0 + (1 : ZMod 2) • h 2 =
          dκ + κ • m₀ + a • d₂L + b • d₂R := by
        ext x
        have h2 : (2 : ZMod 2) = 0 := rfl
        have hgx := congr_fun hgeq x
        have h0x := congr_fun hh0 x
        simp only [g, hL2', hR2', Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_smul] at hgx h0x ⊢
        have hGR : (h 2 x + a * (γ₂L * h 0 x + d₂L x) + b * (γ₂R * h 0 x + d₂R x)) +
            (κ * a2C0 x + dκ x) = 0 := by rw [hgx, zmod2_add_self]
        refine zmod2_eq_of_add_eq_zero ?_
        rw [← hGR, h0x]; ring_nf; simp [h2]
      rw [heqD]
      exact Submodule.add_mem D (Submodule.add_mem D (Submodule.add_mem D hdκ
        (Submodule.smul_mem D _ hm₀)) (Submodule.smul_mem D _ hd₂L)) (Submodule.smul_mem D _ hd₂R)
    have hπ0 := (Submodule.Quotient.mk_eq_zero D).mpr hcomb
    have hdep := (Fintype.linearIndependent_iff.mp hπh_li) ![a * γ₂L + b * γ₂R + κ, 0, 1, 0]
      (by simpa [π, map_add, map_smul, Fin.sum_univ_four] using hπ0) 2
    simp at hdep
  let q₂ : BFun 5 := h 2 + h 1
  have hq₂_quad : IsQuad q₂ := (hS_or_h1 (h 2) (hh_in_S 2)).resolve_left hh2_not_quad
  have hq₂_S : q₂ ∈ S := Submodule.add_mem S (hh_in_S 2) (hh_in_S 1)
  rcases strict_bias_colliding_rank_le_2 hqstar_quad hbias hL2_q hR2_q
    (by rwa [← hh2_eq_mul]) with ⟨a₂, b₂, hrk₂⟩
  have hrk₂' : ∃ α₂' : ZMod 2, quadRank (qstar + q₂ + α₂' • a2C0) ≤ 2 := by
    refine ⟨a₂ * γ₂L + b₂ * γ₂R, ?_⟩
    have heq : C.program.gateLhs ⟨2, by omega⟩ * C.program.gateRhs ⟨2, by omega⟩ + h 1 + qstar +
        a₂ • C.program.gateLhs ⟨2, by omega⟩ + b₂ • C.program.gateRhs ⟨2, by omega⟩ =
        (qstar + q₂ + (a₂ * γ₂L + b₂ * γ₂R) • a2C0) +
        ((a₂ * γ₂L + b₂ * γ₂R) • m₀ + a₂ • d₂L + b₂ • d₂R) := by
      rw [← hh2_eq_mul, hL2', hR2', hh0]
      ext x; simp only [q₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, quadRank_add_affine _ _ (Submodule.add_mem D (Submodule.add_mem D
      (Submodule.smul_mem D _ hm₀) (Submodule.smul_mem D _ hd₂L)) (Submodule.smul_mem D _ hd₂R))] at hrk₂
    exact hrk₂
  rcases hrk₂' with ⟨α₂', hrk_W2⟩
  -- Step 8 (Gate 3): h 3 cannot use h 1, cannot be quadratic, so q₃ := h 3 + h 1 ∈ S ∩ Q and collides!
  have hws3_decomp : ∀ g ∈ wireSpan C.program 3, ∃ (α β γ : ZMod 2) (d : BFun 5),
      IsAffine d ∧ g = α • h 1 + β • q₂ + γ • h 0 + d := by
    intro g hg
    rw [wireSpan, Submodule.mem_sup] at hg
    rcases hg with ⟨d, hd, u, hu, rfl⟩
    have hset : {f : BFun 5 | ∃ i : Fin C.mcSize, i.val < 3 ∧ f = C.program.gateFun i} =
        Set.range (fun t : Fin 3 => h ⟨t.val, by omega⟩) := by
      ext f; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨⟨t.val, by omega⟩, t.isLt, rfl⟩
    rw [hset, Submodule.mem_span_range_iff_exists_fun] at hu
    rcases hu with ⟨c, rfl⟩
    refine ⟨c 1 + c 2, c 2, c 0, d, hd, ?_⟩
    ext x; simp only [q₂, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : (2 : ZMod 2) = 0 := rfl
    ring_nf; simp [h2]
  have hh3_eq_mul : h 3 = C.program.gateLhs ⟨3, by omega⟩ * C.program.gateRhs ⟨3, by omega⟩ :=
    C.program.gateFun_eq_mul ⟨3, by omega⟩
  rcases hws3_decomp _ (gateLhs_mem_wireSpan C.program ⟨3, by omega⟩) with ⟨α₃, δ₃L, γ₃L, d₃L, hd₃L, hL3⟩
  rcases hws3_decomp _ (gateRhs_mem_wireSpan C.program ⟨3, by omega⟩) with ⟨β₃, δ₃R, γ₃R, d₃R, hd₃R, hR3⟩
  have hαβ₃_zero : α₃ = 0 ∧ β₃ = 0 := by
    by_contra hne
    have hne' : α₃ ≠ 0 ∨ β₃ ≠ 0 := by tauto
    have hγ₃ : ∃ δ : ZMod 2, IsQuad (h 3 + δ • h 1) := by
      rcases hS_or_h1 (h 3) (hh_in_S 3) with hq | hq
      · exact ⟨0, by simpa using hq⟩
      · exact ⟨1, by simpa using hq⟩
    rcases hγ₃ with ⟨δ₃, hδ₃q⟩
    let P₃ := δ₃L • q₂ + γ₃L • h 0 + d₃L
    let Q₃ := δ₃R • q₂ + γ₃R • h 0 + d₃R
    have hP₃q : IsQuad P₃ := isQuad_add (isQuad_add (isQuad_smul _ hq₂_quad)
      (isQuad_smul _ hh0_quad)) (isQuad_of_isAffine hd₃L)
    have hQ₃q : IsQuad Q₃ := isQuad_add (isQuad_add (isQuad_smul _ hq₂_quad)
      (isQuad_smul _ hh0_quad)) (isQuad_of_isAffine hd₃R)
    have hh0P_q : IsQuad (h 0 + P) := isQuad_add hh0_quad (isQuad_of_isAffine hPaff)
    have heq_expr : (α₃ • ((h 0 + P) * Qaff) + P₃) * (β₃ • ((h 0 + P) * Qaff) + Q₃) +
        δ₃ • ((h 0 + P) * Qaff) = h 3 + δ₃ • h 1 := by
      rw [← hh1_PQ, hh3_eq_mul, hL3, hR3]; ext x; simp [P₃, Q₃]; ring
    rcases nested_depth2_all_variants hh0P_q (isQuad_of_isAffine hQaff) hP₃q hQ₃q α₃ β₃ δ₃ hne'
      (by rwa [heq_expr]) with ⟨c₁, c₂, c₃, c₄, hrk⟩
    rw [heq_expr] at hrk
    set g := h 3 + δ₃ • h 1 + c₁ • (h 0 + P) + c₂ • Qaff + c₃ • P₃ + c₄ • Q₃
    have hgS : g ∈ S := by
      have hP₃S : P₃ ∈ S := Submodule.add_mem S (Submodule.add_mem S (Submodule.smul_mem S _ hq₂_S)
        (Submodule.smul_mem S _ (hh_in_S 0))) (Submodule.mem_sup_left hd₃L)
      have hQ₃S : Q₃ ∈ S := Submodule.add_mem S (Submodule.add_mem S (Submodule.smul_mem S _ hq₂_S)
        (Submodule.smul_mem S _ (hh_in_S 0))) (Submodule.mem_sup_left hd₃R)
      exact Submodule.add_mem S (Submodule.add_mem S (Submodule.add_mem S (Submodule.add_mem S
        (Submodule.add_mem S (hh_in_S 3) (Submodule.smul_mem S _ (hh_in_S 1)))
        (Submodule.smul_mem S _ (Submodule.add_mem S (hh_in_S 0) (Submodule.mem_sup_left hPaff))))
        (Submodule.smul_mem S _ (Submodule.mem_sup_left hQaff)))
        (Submodule.smul_mem S _ hP₃S)) (Submodule.smul_mem S _ hQ₃S)
    have hgQ : IsQuad g :=
      isQuad_add (isQuad_add (isQuad_add (isQuad_add hδ₃q (isQuad_smul _ hh0P_q))
        (isQuad_smul _ (isQuad_of_isAffine hQaff))) (isQuad_smul _ hP₃q)) (isQuad_smul _ hQ₃q)
    rcases hSQ_rk2 g hgS hgQ hrk with ⟨κ, dκ, hdκ, hgeq⟩
    have hcomb_mem : (c₁ + c₃ * γ₃L + c₄ * γ₃R + κ) • h 0 +
        (δ₃ + c₃ * δ₃L + c₄ * δ₃R) • h 1 + (c₃ * δ₃L + c₄ * δ₃R) • h 2 + (1 : ZMod 2) • h 3 ∈ D := by
      have heqD : (c₁ + c₃ * γ₃L + c₄ * γ₃R + κ) • h 0 +
          (δ₃ + c₃ * δ₃L + c₄ * δ₃R) • h 1 + (c₃ * δ₃L + c₄ * δ₃R) • h 2 + (1 : ZMod 2) • h 3 =
          dκ + κ • m₀ + c₁ • P + c₂ • Qaff + c₃ • d₃L + c₄ • d₃R := by
        ext x
        have h2 : (2 : ZMod 2) = 0 := rfl
        have hgx := congr_fun hgeq x
        have h0x := congr_fun hh0 x
        simp only [g, P₃, Q₃, q₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_smul] at hgx h0x ⊢
        have hGR : (h 3 x + δ₃ * h 1 x + c₁ * (h 0 x + P x) + c₂ * Qaff x +
            c₃ * (δ₃L * (h 2 x + h 1 x) + γ₃L * h 0 x + d₃L x) +
            c₄ * (δ₃R * (h 2 x + h 1 x) + γ₃R * h 0 x + d₃R x)) + (κ * a2C0 x + dκ x) = 0 := by
          rw [hgx, zmod2_add_self]
        refine zmod2_eq_of_add_eq_zero ?_
        rw [← hGR, h0x]; ring_nf; simp [h2]
      rw [heqD]
      exact Submodule.add_mem D (Submodule.add_mem D (Submodule.add_mem D (Submodule.add_mem D
        (Submodule.add_mem D hdκ (Submodule.smul_mem D _ hm₀)) (Submodule.smul_mem D _ hPaff))
        (Submodule.smul_mem D _ hQaff)) (Submodule.smul_mem D _ hd₃L)) (Submodule.smul_mem D _ hd₃R)
    have hπ0 := (Submodule.Quotient.mk_eq_zero D).mpr hcomb_mem
    have hdep := (Fintype.linearIndependent_iff.mp hπh_li)
      ![c₁ + c₃ * γ₃L + c₄ * γ₃R + κ, δ₃ + c₃ * δ₃L + c₄ * δ₃R, c₃ * δ₃L + c₄ * δ₃R, 1]
      (by simpa [π, map_add, map_smul, Fin.sum_univ_four] using hπ0) 3
    simp at hdep
  have hL3' : C.program.gateLhs ⟨3, by omega⟩ = δ₃L • q₂ + γ₃L • h 0 + d₃L := by
    rw [hL3, hαβ₃_zero.1, zero_smul, zero_add]
  have hR3' : C.program.gateRhs ⟨3, by omega⟩ = δ₃R • q₂ + γ₃R • h 0 + d₃R := by
    rw [hR3, hαβ₃_zero.2, zero_smul, zero_add]
  have hL3_q : IsQuad (C.program.gateLhs ⟨3, by omega⟩) := by
    rw [hL3']; exact isQuad_add (isQuad_add (isQuad_smul _ hq₂_quad)
      (isQuad_smul _ hh0_quad)) (isQuad_of_isAffine hd₃L)
  have hR3_q : IsQuad (C.program.gateRhs ⟨3, by omega⟩) := by
    rw [hR3']; exact isQuad_add (isQuad_add (isQuad_smul _ hq₂_quad)
      (isQuad_smul _ hh0_quad)) (isQuad_of_isAffine hd₃R)
  have hh3_not_quad : ¬ IsQuad (h 3) := by
    intro hh3q
    rcases deg2_product_polar_rank_le_2 hL3_q hR3_q (by rwa [← hh3_eq_mul]) with ⟨a, b, hrk⟩
    rw [← hh3_eq_mul] at hrk
    set g := h 3 + a • C.program.gateLhs ⟨3, by omega⟩ + b • C.program.gateRhs ⟨3, by omega⟩
    have hgS : g ∈ S := Submodule.add_mem S (Submodule.add_mem S (hh_in_S 3)
      (Submodule.smul_mem S _ (hws_le_S 3 (by omega) (gateLhs_mem_wireSpan C.program ⟨3, by omega⟩))))
      (Submodule.smul_mem S _ (hws_le_S 3 (by omega) (gateRhs_mem_wireSpan C.program ⟨3, by omega⟩)))
    have hgQ : IsQuad g := isQuad_add (isQuad_add hh3q (isQuad_smul _ hL3_q)) (isQuad_smul _ hR3_q)
    rcases hSQ_rk2 g hgS hgQ hrk with ⟨κ, dκ, hdκ, hgeq⟩
    have hcomb : (a * γ₃L + b * γ₃R + κ) • h 0 + (a * δ₃L + b * δ₃R) • h 1 +
        (a * δ₃L + b * δ₃R) • h 2 + (1 : ZMod 2) • h 3 ∈ D := by
      have heqD : (a * γ₃L + b * γ₃R + κ) • h 0 + (a * δ₃L + b * δ₃R) • h 1 +
          (a * δ₃L + b * δ₃R) • h 2 + (1 : ZMod 2) • h 3 =
          dκ + κ • m₀ + a • d₃L + b • d₃R := by
        ext x
        have h2 : (2 : ZMod 2) = 0 := rfl
        have hgx := congr_fun hgeq x
        have h0x := congr_fun hh0 x
        simp only [g, hL3', hR3', q₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_smul] at hgx h0x ⊢
        have hGR : (h 3 x + a * (δ₃L * (h 2 x + h 1 x) + γ₃L * h 0 x + d₃L x) +
            b * (δ₃R * (h 2 x + h 1 x) + γ₃R * h 0 x + d₃R x)) + (κ * a2C0 x + dκ x) = 0 := by
          rw [hgx, zmod2_add_self]
        refine zmod2_eq_of_add_eq_zero ?_
        rw [← hGR, h0x]; ring_nf; simp [h2]
      rw [heqD]
      exact Submodule.add_mem D (Submodule.add_mem D (Submodule.add_mem D hdκ
        (Submodule.smul_mem D _ hm₀)) (Submodule.smul_mem D _ hd₃L)) (Submodule.smul_mem D _ hd₃R)
    have hπ0 := (Submodule.Quotient.mk_eq_zero D).mpr hcomb
    have hdep := (Fintype.linearIndependent_iff.mp hπh_li)
      ![a * γ₃L + b * γ₃R + κ, a * δ₃L + b * δ₃R, a * δ₃L + b * δ₃R, 1]
      (by simpa [π, map_add, map_smul, Fin.sum_univ_four] using hπ0) 3
    simp at hdep
  let q₃ : BFun 5 := h 3 + h 1
  have hq₃_quad : IsQuad q₃ := (hS_or_h1 (h 3) (hh_in_S 3)).resolve_left hh3_not_quad
  have hq₃_S : q₃ ∈ S := Submodule.add_mem S (hh_in_S 3) (hh_in_S 1)
  rcases strict_bias_colliding_rank_le_2 hqstar_quad hbias hL3_q hR3_q
    (by rwa [← hh3_eq_mul]) with ⟨a₃, b₃, hrk₃⟩
  have hrk₃' : ∃ α₃' β₃' : ZMod 2, quadRank (qstar + q₃ + β₃' • q₂ + α₃' • a2C0) ≤ 2 := by
    refine ⟨a₃ * γ₃L + b₃ * γ₃R, a₃ * δ₃L + b₃ * δ₃R, ?_⟩
    have heq : C.program.gateLhs ⟨3, by omega⟩ * C.program.gateRhs ⟨3, by omega⟩ + h 1 + qstar +
        a₃ • C.program.gateLhs ⟨3, by omega⟩ + b₃ • C.program.gateRhs ⟨3, by omega⟩ =
        (qstar + q₃ + (a₃ * δ₃L + b₃ * δ₃R) • q₂ + (a₃ * γ₃L + b₃ * γ₃R) • a2C0) +
        ((a₃ * γ₃L + b₃ * γ₃R) • m₀ + a₃ • d₃L + b₃ • d₃R) := by
      rw [← hh3_eq_mul, hL3', hR3', hh0]
      ext x; simp only [q₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, quadRank_add_affine _ _ (Submodule.add_mem D (Submodule.add_mem D
      (Submodule.smul_mem D _ hm₀) (Submodule.smul_mem D _ hd₃L)) (Submodule.smul_mem D _ hd₃R))] at hrk₃
    exact hrk₃
  rcases hrk₃' with ⟨α₃', β₃', hrk_W3⟩
  -- Step 9: Collapse to `a2_no_4_rk2_span`!
  -- First show polarMat(a2C0), polarMat(q₂), polarMat(q₃) span polarMat(a2C0), polarMat(a2C1), polarMat(a2C2 opt)!
  have hq_li : LinearIndependent (ZMod 2) ![polarMat a2C0, polarMat q₂, polarMat q₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpm0 : polarMat (c 0 • a2C0 + c 1 • q₂ + c 2 • q₃) = 0 := by
      simpa [Fin.sum_univ_three, polarMat_add, polarMat_smul] using hc
    have hqsum : IsQuad (c 0 • a2C0 + c 1 • q₂ + c 2 • q₃) :=
      isQuad_add (isQuad_add (isQuad_smul _ a2C0_isQuad) (isQuad_smul _ hq₂_quad))
        (isQuad_smul _ hq₃_quad)
    have haff : IsAffine (c 0 • a2C0 + c 1 • q₂ + c 2 • q₃) :=
      (isAffine_iff_isQuad_polarMat_zero _).mpr ⟨hqsum, hpm0⟩
    have hcomb : c 0 • h 0 + (c 1 + c 2) • h 1 + c 1 • h 2 + c 2 • h 3 ∈ D := by
      have heq : c 0 • h 0 + (c 1 + c 2) • h 1 + c 1 • h 2 + c 2 • h 3 =
          (c 0 • a2C0 + c 1 • q₂ + c 2 • q₃) + c 0 • m₀ := by
        rw [hh0]; ext x; simp only [q₂, q₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact Submodule.add_mem D haff (Submodule.smul_mem D _ hm₀)
    have hπ0 := (Submodule.Quotient.mk_eq_zero D).mpr hcomb
    have hdep := (Fintype.linearIndependent_iff.mp hπh_li) ![c 0, c 1 + c 2, c 1, c 2]
      (by simpa [π, map_add, map_smul, Fin.sum_univ_four] using hπ0)
    intro j; fin_cases j
    · exact hdep 0
    · exact hdep 2
    · exact hdep 3
  have hq_in_span3 : ∀ f ∈ S, IsQuad f →
      polarMat f ∈ Submodule.span (ZMod 2) (Set.range ![polarMat a2C0, polarMat a2C1, polarMat (a2C2 opt)]) := by
    intro f hfS hfq
    rcases hSQ_eq f hfS hfq with ⟨d, c₀, c₁, c₂, hd, rfl⟩
    have hd0 : polarMat d = 0 := ((isAffine_iff_isQuad_polarMat_zero d).mp hd).2
    rw [polarMat_add, polarMat_add, polarMat_add, hd0, zero_add, polarMat_smul, polarMat_smul, polarMat_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hspan3_le : Submodule.span (ZMod 2) (Set.range ![polarMat a2C0, polarMat q₂, polarMat q₃]) ≤
      Submodule.span (ZMod 2) (Set.range ![polarMat a2C0, polarMat a2C1, polarMat (a2C2 opt)]) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact hq_in_span3 q₂ hq₂_S hq₂_quad
    · exact hq_in_span3 q₃ hq₃_S hq₃_quad
  have hspan3_eq : Submodule.span (ZMod 2) (Set.range ![polarMat a2C0, polarMat q₂, polarMat q₃]) =
      Submodule.span (ZMod 2) (Set.range ![polarMat a2C0, polarMat a2C1, polarMat (a2C2 opt)]) := by
    refine Submodule.eq_of_le_of_finrank_eq hspan3_le ?_
    have h1 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range ![polarMat a2C0, polarMat q₂, polarMat q₃])) = 3 := by
      rw [finrank_span_eq_card hq_li, Fintype.card_fin]
    have h2 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range ![polarMat a2C0, polarMat a2C1, polarMat (a2C2 opt)])) ≤ 3 := by
      calc Module.finrank (ZMod 2) _
          ≤ (Set.range ![polarMat a2C0, polarMat a2C1, polarMat (a2C2 opt)]).toFinset.card :=
            finrank_span_le_card _
        _ = Fintype.card _ := Set.toFinset_card _
        _ ≤ Fintype.card (Fin 3) := Fintype.card_range_le _
        _ = 3 := Fintype.card_fin 3
    have := Submodule.finrank_mono hspan3_le; omega
  -- Write F 3 + h 1 ∈ S ∩ Q as d₃ + u with u ∈ span(a2C0, a2C1, a2C2 opt)!
  have hF3h1_q : IsQuad (F 3 + h 1) := (hS_or_h1 (F 3) (hF_in_S 3)).resolve_left hF3q
  rcases hSQ_eq (F 3 + h 1) (Submodule.add_mem S (hF_in_S 3) (hh_in_S 1)) hF3h1_q with
    ⟨dF, u0, u1, u2, hdF, hF3h1⟩
  let u : BFun 5 := u0 • a2C0 + u1 • a2C1 + u2 • a2C2 opt
  let q' : BFun 5 := qstar + u
  have hblk := a2_polarMat_match_block opt q' dF hdF (fun x hx0 hx2 => by
    have h1 := congr_fun hF3h1 x
    have h2 := congr_fun hh1_decomp x
    simp only [q', u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, a2C0, hx0, hx2,
      zero_mul] at h1 h2 ⊢
    have hz := zmod2_add_self (qstar x)
    calc qstar x + (u0 * 0 + u1 * a2C1 x + u2 * a2C2 opt x) + dF x
        = qstar x + (dF x + u0 * 0 + u1 * a2C1 x + u2 * a2C2 opt x) := by ring
      _ = qstar x + (F 3 x + h 1 x) := by rw [← h1]
      _ = qstar x + (F 3 x + qstar x) := by rw [h2]; simp
      _ = F 3 x + (qstar x + qstar x) := by ring
      _ = a2C3Base opt x := by rw [hz, add_zero]; simp [F, a2SubMap, hx0, hx2])
  -- Build the 4 rank-≤ 2 matrices W 0..W 3!
  let W : Fin 4 → Matrix (Fin 5) (Fin 5) (ZMod 2) :=
    ![polarMat a2C0,
      polarMat qstar,
      polarMat (qstar + q₂ + α₂' • a2C0),
      polarMat (qstar + q₃ + β₃' • q₂ + α₃' • a2C0)]
  have hWrk : ∀ t : Fin 4, (W t).rank ≤ 2 := by
    intro t; fin_cases t
    · change quadRank a2C0 ≤ 2
      exact quadRank_aff_mul_le_two ⟨0, Pi.single 0 1, fun x => by simp⟩
        ⟨0, Pi.single 2 1, fun x => by simp⟩
    · exact hqstar_rk
    · exact hrk_W2
    · exact hrk_W3
  have hW_has_q2 : polarMat q₂ ∈ Submodule.span (ZMod 2) (Set.range W) := by
    have heq : polarMat q₂ = W 2 + W 1 + α₂' • W 0 := by
      simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        polarMat_add, polarMat_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      ring_nf; simp [h2]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨2, rfl⟩)
      (Submodule.subset_span ⟨1, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  have hW_has_q3 : polarMat q₃ ∈ Submodule.span (ZMod 2) (Set.range W) := by
    have heq : polarMat q₃ = W 3 + W 1 + β₃' • polarMat q₂ + α₃' • W 0 := by
      simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        polarMat_add, polarMat_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      ring_nf; simp [h2]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.subset_span ⟨3, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ hW_has_q2)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  have hspan3_le_W : Submodule.span (ZMod 2) (Set.range ![polarMat a2C0, polarMat a2C1, polarMat (a2C2 opt)]) ≤
      Submodule.span (ZMod 2) (Set.range W) := by
    rw [← hspan3_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; fin_cases j
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact hW_has_q2
    · exact hW_has_q3
  have hW_has_q' : polarMat q' ∈ Submodule.span (ZMod 2) (Set.range W) := by
    have hu_in : polarMat u ∈ Submodule.span (ZMod 2) (Set.range W) := by
      refine hspan3_le_W ?_
      simp only [u, polarMat_add, polarMat_smul]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    rw [show polarMat q' = W 1 + polarMat u from polarMat_add qstar u]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨1, rfl⟩) hu_in
  exact a2_no_4_rk2_span opt (polarMat q') (polarMat_diag q')
    (fun i j => congr_fun (congr_fun (polarMat_transpose q') j) i)
    hblk.1 hblk.2.1 W hWrk (fun j => by
      fin_cases j
      · exact hspan3_le_W (Submodule.subset_span ⟨0, rfl⟩)
      · exact hspan3_le_W (Submodule.subset_span ⟨1, rfl⟩)
      · exact hspan3_le_W (Submodule.subset_span ⟨2, rfl⟩)
      · exact hW_has_q')

/-- **Theorem 3A (`no_4and_a2_subproblem` — Zero-Slack 4-AND Impossibility on `𝔽₂⁵`):**
For EVERY `a₂`-orbit (`opt : Fin 4`) and ARBITRARY (possibly non-quadratic!) functions `f₁, f₂ : BFun 5`,
NO unrestricted 4-AND circuit can compute `a2SubMap opt f₁ f₂`!
(Resolves BOTH Hole #1 via `zero_slack_rigidity` AND Hole #2 via strict-bias collision reduction to Hole #1!) -/
theorem no_4and_a2_subproblem (opt : Fin 4) (f₁ f₂ : BFun 5)
    (C : MCCircuit 5 4) (hC : C.computes (a2SubMap opt f₁ f₂)) :
    5 ≤ C.mcSize := by
  have h4 : 4 ≤ C.mcSize := mcSize_ge_of_indep_mod_affine (a2SubMap_indep_mod_affine opt f₁ f₂) C hC
  by_contra hlt
  have hsz : C.mcSize = 4 := by omega
  by_cases hF3q : IsQuad (a2SubMap opt f₁ f₂ 3)
  · exact no_4and_a2_hole1 opt f₁ f₂ C hC hsz hF3q
  · exact no_4and_a2_hole2 opt f₁ f₂ C hC hsz hF3q

/-- Canonical embedding of the 4 `a₂`-orbit hyperplanes `{a₂ = L(a₀,a₁,b₀,b₁,b₂)}`
from `(x = (a₀, a₁, b₀, b₁, b₂), z = (b₃, a₃))` into `Vec 8`. -/
def embedA2 (opt : Fin 4) : Vec (5 + 2) →ₗ[ZMod 2] Vec 8 where
  toFun v :=
    let x : Vec 5 := fun i => v (Fin.castAdd 2 i)
    ![x 0, x 1, a2L opt x, v 6, x 2, x 3, x 4, v 5]
  map_add' v₁ v₂ := by
    ext i; fin_cases i <;> fin_cases opt <;> simp [a2L]
  map_smul' c v := by
    ext i; fin_cases i <;> fin_cases opt <;> simp [a2L]

lemma embedA2_inj (opt : Fin 4) : Function.Injective (embedA2 opt) := by
  intro v₁ v₂ h
  ext i; fin_cases i
  · exact congr_fun h 0
  · exact congr_fun h 1
  · exact congr_fun h 4
  · exact congr_fun h 5
  · exact congr_fun h 6
  · exact congr_fun h 7
  · exact congr_fun h 3

/-- **Theorem 3B (`mc_trunc4_a2_ge_7`):**
ALL 4 `a₂`-orbit hyperplanes (`a₂ = 0`, `a₂ = b₀`, `a₂ = b₁`, `a₂ = b₂`) have unrestricted **`MC ≥ 7`**! -/
theorem mc_trunc4_a2_ge_7 (opt : Fin 4) (C : MCCircuit 7 4)
    (hC : C.computes (fun j v => truncMul4 j (embedA2 opt v))) : 7 ≤ C.mcSize := by
  let F₀ : Fin 4 → BFun 5 := fun j =>
    match j with
    | 0 => a2C0
    | 1 => a2C1
    | 2 => a2C2 opt
    | 3 => a2C3Base opt
  let T : Fin 4 → Fin 2 → BFun 5 := fun j t x =>
    match j.val, t.val with
    | 3, 0 => x 0
    | 3, 1 => x 2
    | _, _ => 0
  have hlin : ∀ (j : Fin 4) (x : Vec 5) (z : Vec 2),
      truncMul4 j (embedA2 opt (Fin.append x z)) = F₀ j x + ∑ t : Fin 2, z t * T j t x := by
    intro j x z
    have hx0 : Fin.append x z (Fin.castAdd 2 0) = x 0 := Fin.append_left x z 0
    have hx1 : Fin.append x z (Fin.castAdd 2 1) = x 1 := Fin.append_left x z 1
    have hx2 : Fin.append x z (Fin.castAdd 2 2) = x 2 := Fin.append_left x z 2
    have hx3 : Fin.append x z (Fin.castAdd 2 3) = x 3 := Fin.append_left x z 3
    have hx4 : Fin.append x z (Fin.castAdd 2 4) = x 4 := Fin.append_left x z 4
    have hz0 : Fin.append x z (5 : Fin 7) = z 0 := Fin.append_right x z 0
    have hz1 : Fin.append x z (6 : Fin 7) = z 1 := Fin.append_right x z 1
    have hL : a2L opt (fun i => Fin.append x z (Fin.castAdd 2 i)) = a2L opt x := by
      congr 1; ext i; exact Fin.append_left x z i
    fin_cases j
    · simp only [truncMul4, embedA2, F₀, T, a2C0, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val, hx0, hx2]; ring
    · simp only [truncMul4, embedA2, F₀, T, a2C1, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1, hx2, hx3]; ring
    · simp only [truncMul4, embedA2, F₀, T, a2C2, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1, hx2, hx3, hx4, hL]; ring
    · simp only [truncMul4, embedA2, F₀, T, a2C3Base, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1, hx2, hx3, hx4, hz0, hz1, hL]; ring
  have hinj : ∀ v : Vec 2, v ≠ 0 → ∃ (j₀ : Fin 4) (x₁ x₂ : Vec 5),
      (∑ t : Fin 2, v t * T j₀ t x₁) ≠ (∑ t : Fin 2, v t * T j₀ t x₂) := by
    intro v hv
    by_cases hv0 : v 0 = 1
    · refine ⟨3, ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ?_⟩
      simp [T, Fin.sum_univ_two, hv0]
    · have hv0' : v 0 = 0 := by rcases zmod2_eq_zero_or_one (v 0) with h | h; exact h; exact (hv0 h).elim
      have hv1 : v 1 = 1 := by
        rcases zmod2_eq_zero_or_one (v 1) with h | h
        · exfalso; apply hv; ext i; fin_cases i <;> assumption
        · exact h
      refine ⟨3, ![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ?_⟩
      simp [T, Fin.sum_univ_two, hv0', hv1]
  rcases circuit_elim_subspace 2 F₀ T hlin hinj C hC with ⟨h2, f, C', hC'sz, hC'comp⟩
  have h5 : 5 ≤ C'.mcSize := by
    refine no_4and_a2_subproblem opt (fun x => f x 0) (fun x => f x 1) C' ?_
    intro x j
    rw [hC'comp x j]; dsimp only; rw [hlin]
    fin_cases j
    · simp [F₀, T, a2SubMap]
    · simp [F₀, T, a2SubMap]
    · simp [F₀, T, a2SubMap]
    · simp [F₀, T, a2SubMap, Fin.sum_univ_two]; ring
  omega

lemma a2L_add (opt : Fin 4) (x₁ x₂ : Vec 5) : a2L opt (x₁ + x₂) = a2L opt x₁ + a2L opt x₂ := by
  fin_cases opt <;> simp [a2L]

lemma a2L_smul (opt : Fin 4) (c : ZMod 2) (x : Vec 5) : a2L opt (c • x) = c * a2L opt x := by
  fin_cases opt <;> simp [a2L]

/-- Canonical linear embedding of `a₂`-orbit `opt` intersected with `α a₃ + γ b₃ = L(x)`. -/
def embedA2InterA3 (opt : Fin 4) (α γ : ZMod 2) (L : Vec 5) : Vec (5 + 1) →ₗ[ZMod 2] Vec 8 where
  toFun v :=
    let x : Vec 5 := fun i => v (Fin.castAdd 1 i)
    let w : ZMod 2 := v 5
    let Lval : ZMod 2 := L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3 + L 4 * x 4
    let b₃ : ZMod 2 := if α = 1 then w else Lval
    let a₃ : ZMod 2 := if α = 1 then γ * w + Lval else w
    ![x 0, x 1, a2L opt x, a₃, x 2, x 3, x 4, b₃]
  map_add' v₁ v₂ := by
    ext i; fin_cases i
    · simp
    · simp
    · exact a2L_add opt (fun j => v₁ (Fin.castAdd 1 j)) (fun j => v₂ (Fin.castAdd 1 j))
    · dsimp only [Pi.add_apply]; split_ifs
      · simp; ring
      · simp
    · simp
    · simp
    · simp
    · dsimp only [Pi.add_apply]; split_ifs
      · simp
      · simp; ring
  map_smul' c v := by
    ext i; fin_cases i
    · simp
    · simp
    · exact a2L_smul opt c (fun j => v (Fin.castAdd 1 j))
    · dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
      · simp; ring
      · simp
    · simp
    · simp
    · simp
    · dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
      · simp
      · simp; ring

/-- **Theorem 3C (`mc_trunc4_a2_inter_a3_ge_6`):**
ANY `a₂`-orbit rep (`opt : Fin 4`) intersected with ANY hyperplane `α a₃ + γ b₃ = L(a₀..b₂)`
with `(α, γ) ≠ (0, 0)` has unrestricted **`MC ≥ 6`**!
(Uniformly kills all 20 `a₂`-type codimension-2 survivors on the 5 `a₃`-orbits!) -/
theorem mc_trunc4_a2_inter_a3_ge_6 (opt : Fin 4) (α γ : ZMod 2) (L : Vec 5)
    (C : MCCircuit 6 4)
    (hC : C.computes (fun j v => truncMul4 j (embedA2InterA3 opt α γ L v))) : 6 ≤ C.mcSize := by
  let ι := embedA2InterA3 opt α γ L
  let Lx : BFun 5 := fun x => L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3 + L 4 * x 4
  let F₀ : Fin 4 → BFun 5 := fun j =>
    match j with
    | 0 => a2C0
    | 1 => a2C1
    | 2 => a2C2 opt
    | 3 => fun x => a2C3Base opt x + (if α = 1 then x 2 * Lx x else x 0 * Lx x)
  let T : Fin 4 → Fin 1 → BFun 5 := fun j _ x =>
    match j.val with
    | 3 => if α = 1 then x 0 + γ * x 2 else x 2
    | _ => 0
  have hlin : ∀ (j : Fin 4) (x : Vec 5) (z : Vec 1),
      truncMul4 j (ι (Fin.append x z)) = F₀ j x + ∑ t : Fin 1, z t * T j t x := by
    intro j x z
    have hx0 : Fin.append x z (Fin.castAdd 1 0) = x 0 := Fin.append_left x z 0
    have hx1 : Fin.append x z (Fin.castAdd 1 1) = x 1 := Fin.append_left x z 1
    have hx2 : Fin.append x z (Fin.castAdd 1 2) = x 2 := Fin.append_left x z 2
    have hx3 : Fin.append x z (Fin.castAdd 1 3) = x 3 := Fin.append_left x z 3
    have hx4 : Fin.append x z (Fin.castAdd 1 4) = x 4 := Fin.append_left x z 4
    have hz0 : Fin.append x z (5 : Fin 6) = z 0 := Fin.append_right x z 0
    have hL : a2L opt (fun i => Fin.append x z (Fin.castAdd 1 i)) = a2L opt x := by
      congr 1; ext i; exact Fin.append_left x z i
    fin_cases j
    · simp only [truncMul4, ι, embedA2InterA3, F₀, T, a2C0, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val, hx0, hx2]; ring
    · simp only [truncMul4, ι, embedA2InterA3, F₀, T, a2C1, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1, hx2, hx3]; ring
    · simp only [truncMul4, ι, embedA2InterA3, F₀, T, a2C2, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx0, hx1, hx2, hx3, hx4, hL]; ring
    · simp only [truncMul4, ι, embedA2InterA3, F₀, T, Lx, a2C3Base, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hx0, hx1, hx2, hx3, hx4, hz0, hL]
      split_ifs <;> ring
  have hinj : ∀ v : Vec 1, v ≠ 0 → ∃ (j₀ : Fin 4) (x₁ x₂ : Vec 5),
      (∑ t : Fin 1, v t * T j₀ t x₁) ≠ (∑ t : Fin 1, v t * T j₀ t x₂) := by
    intro v hv
    have hv0 : v 0 = 1 := by
      rcases zmod2_eq_zero_or_one (v 0) with h | h
      · exfalso; apply hv; ext i; fin_cases i; exact h
      · exact h
    by_cases hα : α = 1
    · refine ⟨3, ![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ?_⟩
      simp [T, hv0, hα]
    · refine ⟨3, ![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ?_⟩
      simp [T, hv0, hα]
  rcases circuit_elim_subspace 1 F₀ T hlin hinj C hC with ⟨h1, f, C', hC'sz, hC'comp⟩
  have h5 : 5 ≤ C'.mcSize := by
    refine no_4and_a2_subproblem opt
      (fun x => if α = 1 then f x 0 else Lx x)
      (fun x => if α = 1 then Lx x + γ * f x 0 else f x 0) C' ?_
    intro x j
    rw [hC'comp x j]; dsimp only; rw [hlin]
    fin_cases j <;> (simp only [F₀, T, a2SubMap, Fin.sum_univ_one]; (try split_ifs); all_goals ring)
  omega

/-! ## Track 13, Section 4: `Aut(TruncMul₄)`, Universal `𝔽₂⁵` Parity Obstruction (Cond A), and All 5 `a₃`-Orbits (`MC ≥ 7`) -/

/-- Any two injective linear maps `Vec n →ₗ Vec (n + 2)` orthogonal to two distinct nonzero
dual vectors `w₁, w₂` have equal range! -/
lemma range_eq_of_injective_orth2 {n : ℕ} {w₁ w₂ : Vec (n + 2)}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hne : w₁ ≠ w₂)
    (ι₁ ι₂ : Vec n →ₗ[ZMod 2] Vec (n + 2))
    (h1 : Function.Injective ι₁) (h2 : Function.Injective ι₂)
    (ho11 : ∀ y, dotProduct w₁ (ι₁ y) = 0) (ho12 : ∀ y, dotProduct w₂ (ι₁ y) = 0)
    (ho21 : ∀ y, dotProduct w₁ (ι₂ y) = 0) (ho22 : ∀ y, dotProduct w₂ (ι₂ y) = 0) :
    LinearMap.range ι₁ = LinearMap.range ι₂ := by
  let φ₁ : Vec (n + 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => dotProduct w₁ x
      map_add' := dotProduct_add w₁
      map_smul' := fun c x => by simp [dotProduct_smul] }
  let φ₂ : Vec (n + 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => dotProduct w₂ x
      map_add' := dotProduct_add w₂
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hker_dim : ∀ (w : Vec (n + 2)) (hw : w ≠ 0) (φ : Vec (n + 2) →ₗ[ZMod 2] ZMod 2),
      (∀ x, φ x = dotProduct w x) → Module.finrank (ZMod 2) (LinearMap.ker φ) = n + 1 := by
    intro w hw φ hφ
    have hsurj : Function.Surjective φ := by
      have hex : ∃ i₀ : Fin (n + 2), w i₀ = 1 := by
        by_contra h; push Not at h; apply hw; ext i
        rcases zmod2_eq_zero_or_one (w i) with h0 | h1; exact h0; exact (h i h1).elim
      rcases hex with ⟨i₀, hi₀⟩
      intro c; refine ⟨c • Pi.single i₀ 1, ?_⟩
      rw [hφ, dotProduct_smul, dotProduct_single, hi₀]; simp
    have h1' := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi (ZMod 2), Fintype.card_fin] at h1'
    omega
  have hk1 : Module.finrank (ZMod 2) (LinearMap.ker φ₁) = n + 1 := hker_dim w₁ hw₁ φ₁ (fun _ => rfl)
  have hk2 : Module.finrank (ZMod 2) (LinearMap.ker φ₂) = n + 1 := hker_dim w₂ hw₂ φ₂ (fun _ => rfl)
  have hne_ker : LinearMap.ker φ₁ ≠ LinearMap.ker φ₂ := by
    intro heq
    apply hne; ext i
    have hiff : w₁ i = 0 ↔ w₂ i = 0 := by
      have hmem : Pi.single i (1 : ZMod 2) ∈ LinearMap.ker φ₁ ↔ Pi.single i (1 : ZMod 2) ∈ LinearMap.ker φ₂ := by
        rw [heq]
      simpa [φ₁, φ₂, LinearMap.mem_ker, dotProduct_single] using hmem
    rcases zmod2_eq_zero_or_one (w₁ i) with h0 | h1 <;> rcases zmod2_eq_zero_or_one (w₂ i) with g0 | g1
    · rw [h0, g0]
    · exact absurd (hiff.mp h0) (by rw [g1]; decide)
    · exact absurd (hiff.mpr g0) (by rw [h1]; decide)
    · rw [h1, g1]
  have hsup_gt : n + 1 < Module.finrank (ZMod 2) (LinearMap.ker φ₁ ⊔ LinearMap.ker φ₂ : Submodule (ZMod 2) (Vec (n + 2))) := by
    by_contra hle
    have heq1 : LinearMap.ker φ₁ = LinearMap.ker φ₁ ⊔ LinearMap.ker φ₂ :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by
        have := Submodule.finrank_mono (le_sup_left : LinearMap.ker φ₁ ≤ LinearMap.ker φ₁ ⊔ LinearMap.ker φ₂); omega)
    have heq2 : LinearMap.ker φ₂ = LinearMap.ker φ₁ ⊔ LinearMap.ker φ₂ :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (by
        have := Submodule.finrank_mono (le_sup_right : LinearMap.ker φ₂ ≤ LinearMap.ker φ₁ ⊔ LinearMap.ker φ₂); omega)
    exact hne_ker (heq1.trans heq2.symm)
  have hsup_le : Module.finrank (ZMod 2) (LinearMap.ker φ₁ ⊔ LinearMap.ker φ₂ : Submodule (ZMod 2) (Vec (n + 2))) ≤ n + 2 := by
    calc Module.finrank (ZMod 2) (LinearMap.ker φ₁ ⊔ LinearMap.ker φ₂ : Submodule (ZMod 2) (Vec (n + 2)))
        ≤ Module.finrank (ZMod 2) (Vec (n + 2)) := Submodule.finrank_le _
      _ = n + 2 := by rw [Module.finrank_pi (ZMod 2), Fintype.card_fin]
  have hinf_dim : Module.finrank (ZMod 2) (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ : Submodule (ZMod 2) (Vec (n + 2))) = n := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker φ₁) (LinearMap.ker φ₂)
    omega
  have hle1 : LinearMap.range ι₁ ≤ LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ := by
    rintro _ ⟨y, rfl⟩; exact ⟨ho11 y, ho12 y⟩
  have hle2 : LinearMap.range ι₂ ≤ LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ := by
    rintro _ ⟨y, rfl⟩; exact ⟨ho21 y, ho22 y⟩
  have hr1 : Module.finrank (ZMod 2) (LinearMap.range ι₁) = n := by
    rw [LinearMap.finrank_range_of_inj h1, Module.finrank_pi (ZMod 2), Fintype.card_fin]
  have hr2 : Module.finrank (ZMod 2) (LinearMap.range ι₂) = n := by
    rw [LinearMap.finrank_range_of_inj h2, Module.finrank_pi (ZMod 2), Fintype.card_fin]
  have heq1 : LinearMap.range ι₁ = LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ :=
    Submodule.eq_of_le_of_finrank_eq hle1 (by omega)
  have heq2 : LinearMap.range ι₂ = LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ :=
    Submodule.eq_of_le_of_finrank_eq hle2 (by omega)
  rw [heq1, heq2]

/-- Applying any linear combination matrix `A` to the outputs of an `MCCircuit` preserves `mcSize`! -/
lemma circuit_lin_outputs {n m : ℕ} {F : Fin m → BFun n}
    (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (C : MCCircuit n m) (hC : C.computes F) :
    ∃ C' : MCCircuit n m, C'.mcSize = C.mcSize ∧
      C'.computes (fun j x => ∑ i : Fin m, A j i * F i x) := by
  let out' : Fin m → MCAffine (n + C.mcSize) := fun j =>
    { const := ∑ i : Fin m, A j i * (C.outputs i).const
      mask := fun u => ∑ i : Fin m, A j i * (C.outputs i).mask u }
  refine ⟨⟨C.mcSize, C.program, out'⟩, rfl, fun x j => ?_⟩
  simp only [MCCircuit.eval, MCAffine.eval, out']
  have h1 : ∀ i : Fin m, F i x = (C.outputs i).const +
      ∑ u : Fin (n + C.mcSize), (C.outputs i).mask u * C.program.allWires x u :=
    fun i => (hC x i).symm
  simp_rw [h1, mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => by ring

/-! ### Part 4.1: Automorphism Group `Aut(TruncMul₄)` (`swapAB`, `mulUnitA`, `mulUnitB`) & Constructive 12-Orbit Normalization -/

/-- Bundled automorphism of `TruncMul₄` preserving `mcSize`, inner-product duality, and `(a₃, b₃)`-support. -/
structure Trunc4Aut where
  toLin : Vec 8 →ₗ[ZMod 2] Vec 8
  invLin : Vec 8 →ₗ[ZMod 2] Vec 8
  dual : Vec 8 → Vec 8
  left_inv : ∀ v, invLin (toLin v) = v
  right_inv : ∀ v, toLin (invLin v) = v
  dot_eq : ∀ w v, dotProduct w (toLin v) = dotProduct (dual w) v
  pres_a3 : ∀ w, (w 3 = 1 ∨ w 7 = 1) ↔ (dual w 3 = 1 ∨ dual w 7 = 1)
  pullback : ∀ {n : ℕ} (ι : Vec n →ₗ[ZMod 2] Vec 8) (C : MCCircuit n 4),
    C.computes (fun j v => truncMul4 j (toLin (ι v))) →
    ∃ C' : MCCircuit n 4, C'.mcSize = C.mcSize ∧ C'.computes (fun j v => truncMul4 j (ι v))
  pushforward : ∀ {n : ℕ} (ι : Vec n →ₗ[ZMod 2] Vec 8) (C : MCCircuit n 4),
    C.computes (fun j v => truncMul4 j (ι v)) →
    ∃ C' : MCCircuit n 4, C'.mcSize = C.mcSize ∧ C'.computes (fun j v => truncMul4 j (toLin (ι v)))

def Trunc4Aut.id : Trunc4Aut where
  toLin := LinearMap.id
  invLin := LinearMap.id
  dual := fun w => w
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  dot_eq := fun _ _ => rfl
  pres_a3 := fun _ => Iff.rfl
  pullback := fun _ C hC => ⟨C, rfl, hC⟩
  pushforward := fun _ C hC => ⟨C, rfl, hC⟩

def Trunc4Aut.comp (Φ Ψ : Trunc4Aut) : Trunc4Aut where
  toLin := Φ.toLin.comp Ψ.toLin
  invLin := Ψ.invLin.comp Φ.invLin
  dual := fun w => Ψ.dual (Φ.dual w)
  left_inv := fun v => by simp [Φ.left_inv, Ψ.left_inv]
  right_inv := fun v => by simp [Φ.right_inv, Ψ.right_inv]
  dot_eq := fun w v => by simp [Φ.dot_eq, Ψ.dot_eq]
  pres_a3 := fun w => (Φ.pres_a3 w).trans (Ψ.pres_a3 (Φ.dual w))
  pullback := fun ι C hC => by
    rcases Φ.pullback (Ψ.toLin.comp ι) C hC with ⟨C₁, h1, hc1⟩
    rcases Ψ.pullback ι C₁ hc1 with ⟨C₂, h2, hc2⟩
    exact ⟨C₂, h2.trans h1, hc2⟩
  pushforward := fun ι C hC => by
    rcases Ψ.pushforward ι C hC with ⟨C₁, h1, hc1⟩
    rcases Φ.pushforward (Ψ.toLin.comp ι) C₁ hc1 with ⟨C₂, h2, hc2⟩
    exact ⟨C₂, h2.trans h1, hc2⟩

def swapABLin : Vec 8 →ₗ[ZMod 2] Vec 8 where
  toFun v := ![v 4, v 5, v 6, v 7, v 0, v 1, v 2, v 3]
  map_add' v₁ v₂ := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

def Trunc4Aut.swap : Trunc4Aut where
  toLin := swapABLin
  invLin := swapABLin
  dual := fun w => swapABLin w
  left_inv := fun v => by ext i; fin_cases i <;> rfl
  right_inv := fun v => by ext i; fin_cases i <;> rfl
  dot_eq := fun w v => by
    simp only [dotProduct, Fin.sum_univ_eight, swapABLin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  pres_a3 := fun w => by
    simp only [swapABLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val]
    exact or_comm
  pullback := fun ι C hC => ⟨C, rfl, fun v j => by
    rw [hC v j]; dsimp only
    fin_cases j <;> simp [truncMul4, swapABLin] <;> ring⟩
  pushforward := fun ι C hC => ⟨C, rfl, fun v j => by
    rw [hC v j]; dsimp only
    fin_cases j <;> simp [truncMul4, swapABLin] <;> ring⟩

/-- Multiply `a(t)` by unit `1 + p₁ t + p₂ t² + p₃ t³` in `𝔽₂[t]/(t⁴)`, leaving `b(t)` fixed. -/
def mulUnitALin (p₁ p₂ p₃ : ZMod 2) : Vec 8 →ₗ[ZMod 2] Vec 8 where
  toFun v :=
    ![v 0,
      v 1 + p₁ * v 0,
      v 2 + p₁ * v 1 + p₂ * v 0,
      v 3 + p₁ * v 2 + p₂ * v 1 + p₃ * v 0,
      v 4, v 5, v 6, v 7]
  map_add' v₁ v₂ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

def mulUnitADual (p₁ p₂ p₃ : ZMod 2) (w : Vec 8) : Vec 8 :=
  ![w 0 + p₁ * w 1 + p₂ * w 2 + p₃ * w 3,
    w 1 + p₁ * w 2 + p₂ * w 3,
    w 2 + p₁ * w 3,
    w 3,
    w 4, w 5, w 6, w 7]

lemma mulUnitALin_inv (p₁ p₂ p₃ : ZMod 2) (v : Vec 8) :
    mulUnitALin p₁ (p₁ + p₂) (p₁ + p₃) (mulUnitALin p₁ p₂ p₃ v) = v := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hp1 : p₁ * p₁ = p₁ := zmod2_mul_self p₁
  ext i; fin_cases i
  · rfl
  · simp only [mulUnitALin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring_nf; simp [h2]
  · simp only [mulUnitALin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    calc v 2 + p₁ * v 1 + p₂ * v 0 + p₁ * (v 1 + p₁ * v 0) + (p₁ + p₂) * v 0
        = v 2 + (p₁ * p₁ + p₁) * v 0 + 2 * (p₁ * v 1 + p₂ * v 0) := by ring
      _ = v 2 := by rw [hp1, zmod2_add_self, h2]; ring
  · simp only [mulUnitALin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    calc v 3 + p₁ * v 2 + p₂ * v 1 + p₃ * v 0 + p₁ * (v 2 + p₁ * v 1 + p₂ * v 0) +
          (p₁ + p₂) * (v 1 + p₁ * v 0) + (p₁ + p₃) * v 0
        = v 3 + (p₁ * p₁ + p₁) * v 1 + (p₁ * p₁ + p₁) * v 0 +
          2 * (p₁ * v 2 + p₂ * v 1 + p₃ * v 0 + p₁ * p₂ * v 0) := by ring
      _ = v 3 := by rw [hp1, zmod2_add_self, h2]; ring
  · rfl
  · rfl
  · rfl
  · rfl

lemma truncMul4_mulUnitA (p₁ p₂ p₃ : ZMod 2) (v : Vec 8) (j : Fin 4) :
    truncMul4 j (mulUnitALin p₁ p₂ p₃ v) =
    ∑ i : Fin 4,
      (Matrix.of ![![1, 0, 0, 0], ![p₁, 1, 0, 0], ![p₂, p₁, 1, 0], ![p₃, p₂, p₁, 1]] :
        Matrix (Fin 4) (Fin 4) (ZMod 2)) j i * truncMul4 i v := by
  fin_cases j
  · simp [truncMul4, mulUnitALin, Fin.sum_univ_four]
  · simp [truncMul4, mulUnitALin, Fin.sum_univ_four]; ring
  · simp [truncMul4, mulUnitALin, Fin.sum_univ_four]; ring
  · simp [truncMul4, mulUnitALin, Fin.sum_univ_four]; ring

def Trunc4Aut.unitA (p₁ p₂ p₃ : ZMod 2) : Trunc4Aut where
  toLin := mulUnitALin p₁ p₂ p₃
  invLin := mulUnitALin p₁ (p₁ + p₂) (p₁ + p₃)
  dual := mulUnitADual p₁ p₂ p₃
  left_inv := mulUnitALin_inv p₁ p₂ p₃
  right_inv := fun v => by
    have := mulUnitALin_inv p₁ (p₁ + p₂) (p₁ + p₃) v
    have h2 : (2 : ZMod 2) = 0 := rfl
    have heq2 : p₁ + (p₁ + p₂) = p₂ := by
      calc p₁ + (p₁ + p₂) = p₂ + 2 * p₁ := by ring
        _ = p₂ := by rw [h2]; ring
    have heq3 : p₁ + (p₁ + p₃) = p₃ := by
      calc p₁ + (p₁ + p₃) = p₃ + 2 * p₁ := by ring
        _ = p₃ := by rw [h2]; ring
    rwa [heq2, heq3] at this
  dot_eq := fun w v => by
    simp only [dotProduct, Fin.sum_univ_eight, mulUnitALin, mulUnitADual, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  pres_a3 := fun w => by
    simp only [mulUnitADual, Matrix.cons_val]
  pullback := fun ι C hC => by
    let q₁ := p₁; let q₂ := p₁ + p₂; let q₃ := p₁ + p₃
    let A : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      Matrix.of ![![1, 0, 0, 0], ![q₁, 1, 0, 0], ![q₂, q₁, 1, 0], ![q₃, q₂, q₁, 1]]
    rcases circuit_lin_outputs A C hC with ⟨C', hsz, hcomp⟩
    refine ⟨C', hsz, fun v j => ?_⟩
    rw [hcomp v j]
    have hinv := mulUnitALin_inv p₁ p₂ p₃ (ι v)
    have ht := truncMul4_mulUnitA q₁ q₂ q₃ (mulUnitALin p₁ p₂ p₃ (ι v)) j
    rw [hinv] at ht
    exact ht.symm
  pushforward := fun ι C hC => by
    let A : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      Matrix.of ![![1, 0, 0, 0], ![p₁, 1, 0, 0], ![p₂, p₁, 1, 0], ![p₃, p₂, p₁, 1]]
    rcases circuit_lin_outputs A C hC with ⟨C', hsz, hcomp⟩
    refine ⟨C', hsz, fun v j => ?_⟩
    rw [hcomp v j]
    exact (truncMul4_mulUnitA p₁ p₂ p₃ (ι v) j).symm

def Trunc4Aut.unitB (p₁ p₂ p₃ : ZMod 2) : Trunc4Aut :=
  (Trunc4Aut.swap.comp (Trunc4Aut.unitA p₁ p₂ p₃)).comp Trunc4Aut.swap

lemma trunc4Aut_unitB_dual (p₁ p₂ p₃ : ZMod 2) (w : Vec 8) :
    (Trunc4Aut.unitB p₁ p₂ p₃).dual w =
    ![w 0, w 1, w 2, w 3,
      w 4 + p₁ * w 5 + p₂ * w 6 + p₃ * w 7,
      w 5 + p₁ * w 6 + p₂ * w 7,
      w 6 + p₁ * w 7,
      w 7] := by
  ext i; fin_cases i <;>
    simp [Trunc4Aut.unitB, Trunc4Aut.comp, Trunc4Aut.swap, Trunc4Aut.unitA, swapABLin, mulUnitADual]

/-- Helper: kill all lower coordinates of a 4-bit block `(x₀, x₁, x₂, x₃)` below its highest 1-bit
using `mulUnitADual`! -/
lemma exists_unitA_kill_lower (w : Vec 8) :
    (w 3 = 1 → ∃ p₁ p₂ p₃ : ZMod 2,
      mulUnitADual p₁ p₂ p₃ w 0 = 0 ∧ mulUnitADual p₁ p₂ p₃ w 1 = 0 ∧
      mulUnitADual p₁ p₂ p₃ w 2 = 0 ∧ mulUnitADual p₁ p₂ p₃ w 3 = 1) ∧
    (w 3 = 0 → w 2 = 1 → ∃ p₁ p₂ p₃ : ZMod 2,
      mulUnitADual p₁ p₂ p₃ w 0 = 0 ∧ mulUnitADual p₁ p₂ p₃ w 1 = 0 ∧
      mulUnitADual p₁ p₂ p₃ w 2 = 1 ∧ mulUnitADual p₁ p₂ p₃ w 3 = 0) ∧
    (w 3 = 0 → w 2 = 0 → w 1 = 1 → ∃ p₁ p₂ p₃ : ZMod 2,
      mulUnitADual p₁ p₂ p₃ w 0 = 0 ∧ mulUnitADual p₁ p₂ p₃ w 1 = 1 ∧
      mulUnitADual p₁ p₂ p₃ w 2 = 0 ∧ mulUnitADual p₁ p₂ p₃ w 3 = 0) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro h3
    let p₁ := w 2
    let p₂ := w 1 + p₁ * w 2
    let p₃ := w 0 + p₁ * w 1 + p₂ * w 2
    refine ⟨p₁, p₂, p₃, ?_, ?_, ?_, ?_⟩
    · simp only [mulUnitADual, Matrix.cons_val_zero, h3, mul_one, p₃]; ring_nf; simp [h2]
    · simp only [mulUnitADual, Matrix.cons_val_one, Matrix.cons_val, h3, mul_one, p₂]; ring_nf; simp [h2]
    · simp only [mulUnitADual, Matrix.cons_val, h3, mul_one, p₁]; ring_nf; simp [h2]
    · simp [mulUnitADual, h3]
  · intro h3 h2'
    let p₁ := w 1
    let p₂ := w 0 + p₁ * w 1
    refine ⟨p₁, p₂, 0, ?_, ?_, ?_, ?_⟩
    · simp only [mulUnitADual, Matrix.cons_val_zero, h3, h2', mul_one, mul_zero, add_zero, p₂]
      ring_nf; simp [h2]
    · simp only [mulUnitADual, Matrix.cons_val_one, Matrix.cons_val, h3, h2', mul_one, mul_zero, add_zero, p₁]
      ring_nf; simp [h2]
    · simp [mulUnitADual, h3, h2']
    · simp [mulUnitADual, h3]
  · intro h3 h2' h1
    refine ⟨w 0, 0, 0, ?_, ?_, ?_, ?_⟩
    · simp only [mulUnitADual, Matrix.cons_val_zero, h3, h2', h1, mul_one, mul_zero, add_zero]
      ring_nf; simp [h2]
    · simp [mulUnitADual, h3, h2', h1]
    · simp [mulUnitADual, h3, h2']
    · simp [mulUnitADual, h3]

lemma exists_unitB_kill_lower (w : Vec 8) :
    (w 7 = 1 → ∃ p₁ p₂ p₃ : ZMod 2,
      (Trunc4Aut.unitB p₁ p₂ p₃).dual w 4 = 0 ∧ (Trunc4Aut.unitB p₁ p₂ p₃).dual w 5 = 0 ∧
      (Trunc4Aut.unitB p₁ p₂ p₃).dual w 6 = 0 ∧ (Trunc4Aut.unitB p₁ p₂ p₃).dual w 7 = 1) ∧
    (w 7 = 0 → w 6 = 1 → ∃ p₁ p₂ p₃ : ZMod 2,
      (Trunc4Aut.unitB p₁ p₂ p₃).dual w 4 = 0 ∧ (Trunc4Aut.unitB p₁ p₂ p₃).dual w 5 = 0 ∧
      (Trunc4Aut.unitB p₁ p₂ p₃).dual w 6 = 1 ∧ (Trunc4Aut.unitB p₁ p₂ p₃).dual w 7 = 0) ∧
    (w 7 = 0 → w 6 = 0 → w 5 = 1 → ∃ p₁ p₂ p₃ : ZMod 2,
      (Trunc4Aut.unitB p₁ p₂ p₃).dual w 4 = 0 ∧ (Trunc4Aut.unitB p₁ p₂ p₃).dual w 5 = 1 ∧
      (Trunc4Aut.unitB p₁ p₂ p₃).dual w 6 = 0 ∧ (Trunc4Aut.unitB p₁ p₂ p₃).dual w 7 = 0) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro h7
    let p₁ := w 6
    let p₂ := w 5 + p₁ * w 6
    let p₃ := w 4 + p₁ * w 5 + p₂ * w 6
    refine ⟨p₁, p₂, p₃, ?_, ?_, ?_, ?_⟩
    · rw [trunc4Aut_unitB_dual]; simp only [Matrix.cons_val, h7, mul_one, p₃]; ring_nf; simp [h2]
    · rw [trunc4Aut_unitB_dual]; simp only [Matrix.cons_val, h7, mul_one, p₂]; ring_nf; simp [h2]
    · rw [trunc4Aut_unitB_dual]; simp only [Matrix.cons_val, h7, mul_one, p₁]; ring_nf; simp [h2]
    · rw [trunc4Aut_unitB_dual]; simp [h7]
  · intro h7 h6
    let p₁ := w 5
    let p₂ := w 4 + p₁ * w 5
    refine ⟨p₁, p₂, 0, ?_, ?_, ?_, ?_⟩
    · rw [trunc4Aut_unitB_dual]; simp only [Matrix.cons_val, h7, h6, mul_one, mul_zero, add_zero, p₂]
      ring_nf; simp [h2]
    · rw [trunc4Aut_unitB_dual]; simp only [Matrix.cons_val, h7, h6, mul_one, mul_zero, add_zero, p₁]
      ring_nf; simp [h2]
    · rw [trunc4Aut_unitB_dual]; simp [h7, h6]
    · rw [trunc4Aut_unitB_dual]; simp [h7]
  · intro h7 h6 h5
    refine ⟨w 4, 0, 0, ?_, ?_, ?_, ?_⟩
    · rw [trunc4Aut_unitB_dual]; simp only [Matrix.cons_val, h7, h6, h5, mul_one, mul_zero, add_zero]
      ring_nf; simp [h2]
    · rw [trunc4Aut_unitB_dual]; simp [h7, h6, h5]
    · rw [trunc4Aut_unitB_dual]; simp [h7, h6]
    · rw [trunc4Aut_unitB_dual]; simp [h7]

/-- The 12 canonical orbit representative dual vectors of `TruncMul₄`:
- 3 `a₁`-orbits: `![0,1,0,0, 0,0,0,0]`, `![0,1,0,0, 1,0,0,0]`, `![0,1,0,0, 0,1,0,0]`
- 4 `a₂`-orbits: `![0,0,1,0, 0,0,0,0]`, `![0,0,1,0, 1,0,0,0]`, `![0,0,1,0, 0,1,0,0]`, `![0,0,1,0, 0,0,1,0]`
- 5 `a₃`-orbits: `![0,0,0,1, 0,0,0,0]`, `![0,0,0,1, 1,0,0,0]`, `![0,0,0,1, 0,1,0,0]`, `![0,0,0,1, 0,0,1,0]`, `![0,0,0,1, 0,0,0,1]` -/
def repA1Type1 (β : ZMod 2) : Vec 8 := ![0, 1, 0, 0, β, 0, 0, 0]
def repA1Type2 : Vec 8 := ![0, 1, 0, 0, 0, 1, 0, 0]
def repA2 (opt : Fin 4) : Vec 8 :=
  match opt.val with
  | 0 => ![0, 0, 1, 0, 0, 0, 0, 0]
  | 1 => ![0, 0, 1, 0, 1, 0, 0, 0]
  | 2 => ![0, 0, 1, 0, 0, 1, 0, 0]
  | _ => ![0, 0, 1, 0, 0, 0, 1, 0]
def repA3 (r : Fin 5) : Vec 8 :=
  match r.val with
  | 0 => ![0, 0, 0, 1, 0, 0, 0, 0]
  | 1 => ![0, 0, 0, 1, 1, 0, 0, 0]
  | 2 => ![0, 0, 0, 1, 0, 1, 0, 0]
  | 3 => ![0, 0, 0, 1, 0, 0, 1, 0]
  | _ => ![0, 0, 0, 1, 0, 0, 0, 1]

/-- **Constructive Orbit Normalization Theorem (`trunc4_orbit_normalize`):**
Every dual vector `w : Vec 8` outside `span{e₀, e₄}` is mapped by an explicit `Φ : Trunc4Aut`
to one of the 12 canonical orbit representatives (`3 a₁ + 4 a₂ + 5 a₃`), and if `w 3 = 0 ∧ w 7 = 0`
it lands among the 7 `a₁`/`a₂` representatives! -/
theorem trunc4_orbit_normalize (w : Vec 8)
    (hnt : w 1 = 1 ∨ w 2 = 1 ∨ w 3 = 1 ∨ w 5 = 1 ∨ w 6 = 1 ∨ w 7 = 1) :
    ∃ Φ : Trunc4Aut,
      ((∃ β : ZMod 2, Φ.dual w = repA1Type1 β) ∨
       (Φ.dual w = repA1Type2) ∨
       (∃ opt : Fin 4, Φ.dual w = repA2 opt) ∨
       (∃ r : Fin 5, Φ.dual w = repA3 r)) := by
  -- Helper: given u with u 0..3 already pure e_k and b-part bounded by index k, kill lower b-bits!
  have norm_b_le3 : ∀ u : Vec 8, u 0 = 0 → u 1 = 0 → u 2 = 0 → u 3 = 1 →
      ∃ Ψ : Trunc4Aut, ∃ r : Fin 5, Ψ.dual u = repA3 r := by
    intro u h0 h1 h2 h3
    rcases zmod2_eq_zero_or_one (u 7) with h7 | h7
    · rcases zmod2_eq_zero_or_one (u 6) with h6 | h6
      · rcases zmod2_eq_zero_or_one (u 5) with h5 | h5
        · rcases zmod2_eq_zero_or_one (u 4) with h4 | h4
          · exact ⟨Trunc4Aut.id, 0, by ext i; fin_cases i <;> simp [Trunc4Aut.id, repA3, h0, h1, h2, h3, h4, h5, h6, h7]⟩
          · exact ⟨Trunc4Aut.id, 1, by ext i; fin_cases i <;> simp [Trunc4Aut.id, repA3, h0, h1, h2, h3, h4, h5, h6, h7]⟩
        · rcases (exists_unitB_kill_lower u).2.2 h7 h6 h5 with ⟨p₁, p₂, p₃, hb4, hb5, hb6, hb7⟩
          refine ⟨Trunc4Aut.unitB p₁ p₂ p₃, 2, ?_⟩
          ext i; fin_cases i
          · rw [trunc4Aut_unitB_dual]; simp [repA3, h0]
          · rw [trunc4Aut_unitB_dual]; simp [repA3, h1]
          · rw [trunc4Aut_unitB_dual]; simp [repA3, h2]
          · rw [trunc4Aut_unitB_dual]; simp [repA3, h3]
          · exact hb4
          · exact hb5
          · exact hb6
          · exact hb7
      · rcases (exists_unitB_kill_lower u).2.1 h7 h6 with ⟨p₁, p₂, p₃, hb4, hb5, hb6, hb7⟩
        refine ⟨Trunc4Aut.unitB p₁ p₂ p₃, 3, ?_⟩
        ext i; fin_cases i
        · rw [trunc4Aut_unitB_dual]; simp [repA3, h0]
        · rw [trunc4Aut_unitB_dual]; simp [repA3, h1]
        · rw [trunc4Aut_unitB_dual]; simp [repA3, h2]
        · rw [trunc4Aut_unitB_dual]; simp [repA3, h3]
        · exact hb4
        · exact hb5
        · exact hb6
        · exact hb7
    · rcases (exists_unitB_kill_lower u).1 h7 with ⟨p₁, p₂, p₃, hb4, hb5, hb6, hb7⟩
      refine ⟨Trunc4Aut.unitB p₁ p₂ p₃, 4, ?_⟩
      ext i; fin_cases i
      · rw [trunc4Aut_unitB_dual]; simp [repA3, h0]
      · rw [trunc4Aut_unitB_dual]; simp [repA3, h1]
      · rw [trunc4Aut_unitB_dual]; simp [repA3, h2]
      · rw [trunc4Aut_unitB_dual]; simp [repA3, h3]
      · exact hb4
      · exact hb5
      · exact hb6
      · exact hb7
  have norm_b_le2 : ∀ u : Vec 8, u 0 = 0 → u 1 = 0 → u 2 = 1 → u 3 = 0 → u 7 = 0 →
      ∃ Ψ : Trunc4Aut, ∃ opt : Fin 4, Ψ.dual u = repA2 opt := by
    intro u h0 h1 h2 h3 h7
    rcases zmod2_eq_zero_or_one (u 6) with h6 | h6
    · rcases zmod2_eq_zero_or_one (u 5) with h5 | h5
      · rcases zmod2_eq_zero_or_one (u 4) with h4 | h4
        · exact ⟨Trunc4Aut.id, 0, by ext i; fin_cases i <;> simp [Trunc4Aut.id, repA2, h0, h1, h2, h3, h4, h5, h6, h7]⟩
        · exact ⟨Trunc4Aut.id, 1, by ext i; fin_cases i <;> simp [Trunc4Aut.id, repA2, h0, h1, h2, h3, h4, h5, h6, h7]⟩
      · rcases (exists_unitB_kill_lower u).2.2 h7 h6 h5 with ⟨p₁, p₂, p₃, hb4, hb5, hb6, hb7⟩
        refine ⟨Trunc4Aut.unitB p₁ p₂ p₃, 2, ?_⟩
        ext i; fin_cases i
        · rw [trunc4Aut_unitB_dual]; simp [repA2, h0]
        · rw [trunc4Aut_unitB_dual]; simp [repA2, h1]
        · rw [trunc4Aut_unitB_dual]; simp [repA2, h2]
        · rw [trunc4Aut_unitB_dual]; simp [repA2, h3]
        · exact hb4
        · exact hb5
        · exact hb6
        · exact hb7
    · rcases (exists_unitB_kill_lower u).2.1 h7 h6 with ⟨p₁, p₂, p₃, hb4, hb5, hb6, hb7⟩
      refine ⟨Trunc4Aut.unitB p₁ p₂ p₃, 3, ?_⟩
      ext i; fin_cases i
      · rw [trunc4Aut_unitB_dual]; simp [repA2, h0]
      · rw [trunc4Aut_unitB_dual]; simp [repA2, h1]
      · rw [trunc4Aut_unitB_dual]; simp [repA2, h2]
      · rw [trunc4Aut_unitB_dual]; simp [repA2, h3]
      · exact hb4
      · exact hb5
      · exact hb6
      · exact hb7
  have norm_b_le1 : ∀ u : Vec 8, u 0 = 0 → u 1 = 1 → u 2 = 0 → u 3 = 0 → u 6 = 0 → u 7 = 0 →
      ∃ Ψ : Trunc4Aut, (∃ β : ZMod 2, Ψ.dual u = repA1Type1 β) ∨ Ψ.dual u = repA1Type2 := by
    intro u h0 h1 h2 h3 h6 h7
    rcases zmod2_eq_zero_or_one (u 5) with h5 | h5
    · refine ⟨Trunc4Aut.id, Or.inl ⟨u 4, ?_⟩⟩
      ext i; fin_cases i <;> simp [Trunc4Aut.id, repA1Type1, h0, h1, h2, h3, h5, h6, h7]
    · rcases (exists_unitB_kill_lower u).2.2 h7 h6 h5 with ⟨p₁, p₂, p₃, hb4, hb5, hb6, hb7⟩
      refine ⟨Trunc4Aut.unitB p₁ p₂ p₃, Or.inr ?_⟩
      ext i; fin_cases i
      · rw [trunc4Aut_unitB_dual]; simp [repA1Type2, h0]
      · rw [trunc4Aut_unitB_dual]; simp [repA1Type2, h1]
      · rw [trunc4Aut_unitB_dual]; simp [repA1Type2, h2]
      · rw [trunc4Aut_unitB_dual]; simp [repA1Type2, h3]
      · exact hb4
      · exact hb5
      · exact hb6
      · exact hb7
  -- Now dispatch by highest active degree k ∈ {3, 2, 1}!
  by_cases hk3 : w 3 = 1 ∨ w 7 = 1
  · -- Degree 3: ensure a₃ coeff = 1 via optional swap
    have hex1 : ∃ Φ₁ : Trunc4Aut, Φ₁.dual w 3 = 1 := by
      rcases hk3 with h3 | h7
      · exact ⟨Trunc4Aut.id, h3⟩
      · exact ⟨Trunc4Aut.swap, by simpa [Trunc4Aut.swap, swapABLin] using h7⟩
    rcases hex1 with ⟨Φ₁, h3⟩
    rcases (exists_unitA_kill_lower (Φ₁.dual w)).1 h3 with ⟨p₁, p₂, p₃, ha0, ha1, ha2, ha3⟩
    rcases norm_b_le3 ((Trunc4Aut.unitA p₁ p₂ p₃).dual (Φ₁.dual w)) ha0 ha1 ha2 ha3 with ⟨Ψ, r, hr⟩
    exact ⟨(Φ₁.comp (Trunc4Aut.unitA p₁ p₂ p₃)).comp Ψ, Or.inr (Or.inr (Or.inr ⟨r, hr⟩))⟩
  · push Not at hk3
    have hw3 : w 3 = 0 := by rcases zmod2_eq_zero_or_one (w 3) with h | h; exact h; exact (hk3.1 h).elim
    have hw7 : w 7 = 0 := by rcases zmod2_eq_zero_or_one (w 7) with h | h; exact h; exact (hk3.2 h).elim
    by_cases hk2 : w 2 = 1 ∨ w 6 = 1
    · -- Degree 2: ensure a₂ coeff = 1 while keeping a₃ = b₃ = 0
      have hex1 : ∃ Φ₁ : Trunc4Aut, Φ₁.dual w 2 = 1 ∧ Φ₁.dual w 3 = 0 ∧ Φ₁.dual w 7 = 0 := by
        rcases hk2 with h2 | h6
        · exact ⟨Trunc4Aut.id, h2, hw3, hw7⟩
        · exact ⟨Trunc4Aut.swap, by simp [Trunc4Aut.swap, swapABLin, h6],
            by simp [Trunc4Aut.swap, swapABLin, hw7], by simp [Trunc4Aut.swap, swapABLin, hw3]⟩
      rcases hex1 with ⟨Φ₁, h2, h3, h7⟩
      rcases (exists_unitA_kill_lower (Φ₁.dual w)).2.1 h3 h2 with ⟨p₁, p₂, p₃, ha0, ha1, ha2, ha3⟩
      have hb7 : (Trunc4Aut.unitA p₁ p₂ p₃).dual (Φ₁.dual w) 7 = 0 := by
        simpa [Trunc4Aut.unitA, mulUnitADual] using h7
      rcases norm_b_le2 ((Trunc4Aut.unitA p₁ p₂ p₃).dual (Φ₁.dual w)) ha0 ha1 ha2 ha3 hb7 with ⟨Ψ, opt, hopt⟩
      exact ⟨(Φ₁.comp (Trunc4Aut.unitA p₁ p₂ p₃)).comp Ψ, Or.inr (Or.inr (Or.inl ⟨opt, hopt⟩))⟩
    · push Not at hk2
      have hw2 : w 2 = 0 := by rcases zmod2_eq_zero_or_one (w 2) with h | h; exact h; exact (hk2.1 h).elim
      have hw6 : w 6 = 0 := by rcases zmod2_eq_zero_or_one (w 6) with h | h; exact h; exact (hk2.2 h).elim
      have hk1 : w 1 = 1 ∨ w 5 = 1 := by
        rcases hnt with h | h | h | h | h | h
        · exact Or.inl h
        · exact (hk2.1 h).elim
        · exact (hk3.1 h).elim
        · exact Or.inr h
        · exact (hk2.2 h).elim
        · exact (hk3.2 h).elim
      have hex1 : ∃ Φ₁ : Trunc4Aut, Φ₁.dual w 1 = 1 ∧ Φ₁.dual w 2 = 0 ∧ Φ₁.dual w 3 = 0 ∧
          Φ₁.dual w 6 = 0 ∧ Φ₁.dual w 7 = 0 := by
        rcases hk1 with h1 | h5
        · exact ⟨Trunc4Aut.id, h1, hw2, hw3, hw6, hw7⟩
        · exact ⟨Trunc4Aut.swap,
            by simp [Trunc4Aut.swap, swapABLin, h5], by simp [Trunc4Aut.swap, swapABLin, hw6],
            by simp [Trunc4Aut.swap, swapABLin, hw7], by simp [Trunc4Aut.swap, swapABLin, hw2],
            by simp [Trunc4Aut.swap, swapABLin, hw3]⟩
      rcases hex1 with ⟨Φ₁, h1, h2, h3, h6, h7⟩
      rcases (exists_unitA_kill_lower (Φ₁.dual w)).2.2 h3 h2 h1 with ⟨p₁, p₂, p₃, ha0, ha1, ha2, ha3⟩
      have hb6 : (Trunc4Aut.unitA p₁ p₂ p₃).dual (Φ₁.dual w) 6 = 0 := by
        simpa [Trunc4Aut.unitA, mulUnitADual] using h6
      have hb7 : (Trunc4Aut.unitA p₁ p₂ p₃).dual (Φ₁.dual w) 7 = 0 := by
        simpa [Trunc4Aut.unitA, mulUnitADual] using h7
      rcases norm_b_le1 ((Trunc4Aut.unitA p₁ p₂ p₃).dual (Φ₁.dual w)) ha0 ha1 ha2 ha3 hb6 hb7 with ⟨Ψ, hres⟩
      rcases hres with ⟨β, hβ⟩ | h2r
      · exact ⟨(Φ₁.comp (Trunc4Aut.unitA p₁ p₂ p₃)).comp Ψ, Or.inl ⟨β, hβ⟩⟩
      · exact ⟨(Φ₁.comp (Trunc4Aut.unitA p₁ p₂ p₃)).comp Ψ, Or.inr (Or.inl h2r)⟩

lemma mc_trunc4_a1_type1_inter_a3_orth (β : ZMod 2) (w₁' : Vec 8)
    (ha3' : w₁' 3 = 1 ∨ w₁' 7 = 1) :
    ∃ ι_can : Vec 6 →ₗ[ZMod 2] Vec 8,
      Function.Injective ι_can ∧
      (∀ y, dotProduct w₁' (ι_can y) = 0) ∧
      (∀ y, dotProduct (repA1Type1 β) (ι_can y) = 0) ∧
      (∀ C' : MCCircuit 6 4, C'.computes (fun j y => truncMul4 j (ι_can y)) → 6 ≤ C'.mcSize) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  let α := w₁' 3
  let γ := w₁' 7
  let L : Vec 5 := ![w₁' 0, w₁' 2, w₁' 4 + β * w₁' 1, w₁' 5, w₁' 6]
  let ι_can : Vec (4 + 2) →ₗ[ZMod 2] Vec 8 :=
    { toFun := fun v =>
        let x : Vec 4 := fun i => v (Fin.castAdd 2 i)
        let b₂ : ZMod 2 := v 4
        let w : ZMod 2 := v 5
        let Lval : ZMod 2 := L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3 + L 4 * b₂
        let b₃ : ZMod 2 := if α = 1 then w else Lval
        let a₃ : ZMod 2 := if α = 1 then γ * w + Lval else w
        ![x 0, β * x 2, x 1, a₃, x 2, x 3, b₂, b₃]
      map_add' := fun v₁ v₂ => by
        ext i; fin_cases i <;> dsimp only [Pi.add_apply] <;> split_ifs <;> simp <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
          split_ifs <;> simp <;> ring }
  refine ⟨ι_can, ?_, ?_, ?_, mc_trunc4_a1_type1_inter_a3_ge_6 β α γ L⟩
  · intro v₁ v₂ h
    have h0 := congr_fun h 0; have h2' := congr_fun h 2; have h3 := congr_fun h 3
    have h4 := congr_fun h 4; have h5 := congr_fun h 5; have h6 := congr_fun h 6; have h7 := congr_fun h 7
    ext i; fin_cases i
    · exact h0
    · exact h2'
    · exact h4
    · exact h5
    · exact h6
    · by_cases hα : α = 1
      · simpa [ι_can, hα] using h7
      · simpa [ι_can, hα] using h3
  · intro y
    simp only [dotProduct, Fin.sum_univ_eight, ι_can, L, α, γ, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases zmod2_eq_zero_or_one (w₁' 3) with h3 | h3
    · have h7 : w₁' 7 = 1 := ha3'.resolve_left (by rw [h3]; decide)
      simp only [h3, h7, show (0 : ZMod 2) ≠ 1 from by decide, ↓reduceIte, zero_mul, one_mul]
      ring_nf; simp [h2]
    · simp only [h3, ↓reduceIte, one_mul]; ring_nf; simp [h2]
  · intro y
    simp only [repA1Type1, dotProduct, Fin.sum_univ_eight, ι_can, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf; simp [h2]

lemma mc_trunc4_a1_type2_inter_a3_orth (w₁' : Vec 8)
    (ha3' : w₁' 3 = 1 ∨ w₁' 7 = 1) :
    ∃ ι_can : Vec 6 →ₗ[ZMod 2] Vec 8,
      Function.Injective ι_can ∧
      (∀ y, dotProduct w₁' (ι_can y) = 0) ∧
      (∀ y, dotProduct repA1Type2 (ι_can y) = 0) ∧
      (∀ C' : MCCircuit 6 4, C'.computes (fun j y => truncMul4 j (ι_can y)) → 6 ≤ C'.mcSize) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  let α := w₁' 3
  let γ := w₁' 7
  let L : Vec 5 := ![w₁' 0, w₁' 2, w₁' 4, w₁' 1 + w₁' 5, w₁' 2 + w₁' 6]
  let ι_can : Vec (4 + 2) →ₗ[ZMod 2] Vec 8 :=
    { toFun := fun v =>
        let x : Vec 4 := fun i => v (Fin.castAdd 2 i)
        let b₂ : ZMod 2 := v 4
        let w : ZMod 2 := v 5
        let Lval : ZMod 2 := L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3 + L 4 * b₂
        let b₃ : ZMod 2 := if α = 1 then w else Lval
        let a₃ : ZMod 2 := if α = 1 then γ * w + Lval else w
        ![x 0, x 3, x 1 + b₂, a₃, x 2, x 3, b₂, b₃]
      map_add' := fun v₁ v₂ => by
        ext i; fin_cases i <;> dsimp only [Pi.add_apply] <;> split_ifs <;> simp <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
          split_ifs <;> simp <;> ring }
  refine ⟨ι_can, ?_, ?_, ?_, mc_trunc4_a1_type2_inter_a3_ge_6 α γ L⟩
  · intro v₁ v₂ h
    have h0 := congr_fun h 0; have h2' := congr_fun h 2; have h3 := congr_fun h 3
    have h4 := congr_fun h 4; have h5 := congr_fun h 5; have h6 := congr_fun h 6; have h7 := congr_fun h 7
    dsimp only [ι_can, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h2' h3 h4 h5 h6 h7
    have h2'' : v₁ 1 + v₁ 4 = v₂ 1 + v₂ 4 := h2'
    have h1 : v₁ 1 = v₂ 1 := by
      calc v₁ 1 = (v₁ 1 + v₁ 4) + v₁ 4 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (v₂ 1 + v₂ 4) + v₂ 4 := by rw [h2'', h6]
        _ = v₂ 1 := by rw [add_assoc, zmod2_add_self, add_zero]
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h4
    · exact h5
    · exact h6
    · by_cases hα : α = 1
      · simpa [hα] using h7
      · simpa [hα] using h3
  · intro y
    simp only [dotProduct, Fin.sum_univ_eight, ι_can, L, α, γ, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases zmod2_eq_zero_or_one (w₁' 3) with h3 | h3
    · have h7 : w₁' 7 = 1 := ha3'.resolve_left (by rw [h3]; decide)
      simp only [h3, h7, show (0 : ZMod 2) ≠ 1 from by decide, ↓reduceIte, zero_mul, one_mul]
      ring_nf; simp [h2]
    · simp only [h3, ↓reduceIte, one_mul]; ring_nf; simp [h2]
  · intro y
    simp only [repA1Type2, dotProduct, Fin.sum_univ_eight, ι_can, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf; simp [h2]

lemma mc_trunc4_a2_inter_a3_orth (opt : Fin 4) (w₁' : Vec 8)
    (ha3' : w₁' 3 = 1 ∨ w₁' 7 = 1) :
    ∃ ι_can : Vec 6 →ₗ[ZMod 2] Vec 8,
      Function.Injective ι_can ∧
      (∀ y, dotProduct w₁' (ι_can y) = 0) ∧
      (∀ y, dotProduct (repA2 opt) (ι_can y) = 0) ∧
      (∀ C' : MCCircuit 6 4, C'.computes (fun j y => truncMul4 j (ι_can y)) → 6 ≤ C'.mcSize) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  let α := w₁' 3
  let γ := w₁' 7
  let L : Vec 5 :=
    ![w₁' 0, w₁' 1,
      w₁' 4 + (if opt.val = 1 then w₁' 2 else 0),
      w₁' 5 + (if opt.val = 2 then w₁' 2 else 0),
      w₁' 6 + (if opt.val = 3 then w₁' 2 else 0)]
  let ι_can : Vec (5 + 1) →ₗ[ZMod 2] Vec 8 := embedA2InterA3 opt α γ L
  refine ⟨ι_can, ?_, ?_, ?_, mc_trunc4_a2_inter_a3_ge_6 opt α γ L⟩
  · intro v₁ v₂ h
    have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h3 := congr_fun h 3
    have h4 := congr_fun h 4; have h5 := congr_fun h 5; have h6 := congr_fun h 6; have h7 := congr_fun h 7
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h4
    · exact h5
    · exact h6
    · by_cases hα : α = 1
      · simpa [ι_can, embedA2InterA3, hα] using h7
      · simpa [ι_can, embedA2InterA3, hα] using h3
  · intro y
    let x : Vec 5 := fun i => y (Fin.castAdd 1 i)
    let Lval : ZMod 2 := L 0 * x 0 + L 1 * x 1 + L 2 * x 2 + L 3 * x 3 + L 4 * x 4
    have hL_eq : Lval = w₁' 0 * x 0 + w₁' 1 * x 1 + w₁' 2 * a2L opt x +
        w₁' 4 * x 2 + w₁' 5 * x 3 + w₁' 6 * x 4 := by
      fin_cases opt <;> simp [Lval, L, a2L] <;> ring
    have hdot_expand : dotProduct w₁' (ι_can y) =
        Lval + w₁' 3 * (if α = 1 then γ * y 5 + Lval else y 5) +
        w₁' 7 * (if α = 1 then y 5 else Lval) := by
      simp only [dotProduct, Fin.sum_univ_eight, ι_can, embedA2InterA3, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change w₁' 0 * x 0 + w₁' 1 * x 1 + w₁' 2 * a2L opt x +
          w₁' 3 * (if α = 1 then γ * y 5 + Lval else y 5) +
          w₁' 4 * x 2 + w₁' 5 * x 3 + w₁' 6 * x 4 +
          w₁' 7 * (if α = 1 then y 5 else Lval) = _
      rw [hL_eq]; ring
    rw [hdot_expand]
    rcases zmod2_eq_zero_or_one (w₁' 3) with h3 | h3
    · have h7 : w₁' 7 = 1 := ha3'.resolve_left (by rw [h3]; decide)
      simp only [α, h3, h7, show (0 : ZMod 2) ≠ 1 from by decide, ↓reduceIte, zero_mul, one_mul, add_zero]
      exact zmod2_add_self Lval
    · simp only [α, γ, h3, ↓reduceIte, one_mul]
      ring_nf; simp [h2]
  · intro y
    have h0 : repA2 opt 0 = 0 := by fin_cases opt <;> rfl
    have h1 : repA2 opt 1 = 0 := by fin_cases opt <;> rfl
    have h3 : repA2 opt 3 = 0 := by fin_cases opt <;> rfl
    have h7 : repA2 opt 7 = 0 := by fin_cases opt <;> rfl
    have hdot : dotProduct (repA2 opt) (ι_can y) =
        repA2 opt 2 * a2L opt (fun i => y (Fin.castAdd 1 i)) +
        repA2 opt 4 * y (Fin.castAdd 1 2) + repA2 opt 5 * y (Fin.castAdd 1 3) +
        repA2 opt 6 * y (Fin.castAdd 1 4) := by
      rw [dotProduct, Fin.sum_univ_eight, h0, h1, h3, h7]
      simp only [zero_mul, zero_add, add_zero]
      rfl
    rw [hdot]
    fin_cases opt <;> simp [repA2, a2L, zmod2_add_self]

/-- **Uniform Codimension-2 Theorem (`mc_trunc4_a3_inter_non_a3_ge_6`):**
ANY `a₃`-type hyperplane (`w₁ 3 = 1 ∨ w₁ 7 = 1`) intersected with ANY non-`a₃` non-exceptional hyperplane
(`w₂ 3 = 0 ∧ w₂ 7 = 0` and `w₂ ∉ span{e₀, e₄}`) has unrestricted **`MC ≥ 6`**!
(Uniformly covers all 300 `(outer representative, inner normal)` pairs with `w 6 = 0` across the 5 `a₃`-orbits.) -/
theorem mc_trunc4_a3_inter_non_a3_ge_6 (w₁ w₂ : Vec 8)
    (ha3 : w₁ 3 = 1 ∨ w₁ 7 = 1)
    (hna3 : w₂ 3 = 0 ∧ w₂ 7 = 0)
    (hnt : w₂ 1 = 1 ∨ w₂ 2 = 1 ∨ w₂ 5 = 1 ∨ w₂ 6 = 1)
    (ι : Vec 6 →ₗ[ZMod 2] Vec 8) (hinj : Function.Injective ι)
    (ho1 : ∀ y, dotProduct w₁ (ι y) = 0) (ho2 : ∀ y, dotProduct w₂ (ι y) = 0)
    (C : MCCircuit 6 4) (hC : C.computes (fun j y => truncMul4 j (ι y))) :
    6 ≤ C.mcSize := by
  have hnt' : w₂ 1 = 1 ∨ w₂ 2 = 1 ∨ w₂ 3 = 1 ∨ w₂ 5 = 1 ∨ w₂ 6 = 1 ∨ w₂ 7 = 1 := by tauto
  rcases trunc4_orbit_normalize w₂ hnt' with ⟨Φ, hnorm⟩
  let w₁' := Φ.dual w₁
  let w₂' := Φ.dual w₂
  have ha3' : w₁' 3 = 1 ∨ w₁' 7 = 1 := (Φ.pres_a3 w₁).mp ha3
  have hna3' : ¬ (w₂' 3 = 1 ∨ w₂' 7 = 1) := by
    intro h; have := (Φ.pres_a3 w₂).mpr h
    rcases this with h3 | h7
    · rw [hna3.1] at h3; exact absurd h3 (by decide)
    · rw [hna3.2] at h7; exact absurd h7 (by decide)
  let ι_norm : Vec 6 →ₗ[ZMod 2] Vec 8 := Φ.invLin.comp ι
  have hinj_norm : Function.Injective ι_norm := by
    intro y₁ y₂ h
    apply hinj
    have := congr_arg Φ.toLin h
    simpa [ι_norm, Φ.right_inv] using this
  have ho1' : ∀ y, dotProduct w₁' (ι_norm y) = 0 := by
    intro y; rw [← Φ.dot_eq]; simpa [ι_norm, Φ.right_inv] using ho1 y
  have ho2' : ∀ y, dotProduct w₂' (ι_norm y) = 0 := by
    intro y; rw [← Φ.dot_eq]; simpa [ι_norm, Φ.right_inv] using ho2 y
  have hC_norm : ∃ C₁ : MCCircuit 6 4, C₁.mcSize = C.mcSize ∧
      C₁.computes (fun j y => truncMul4 j (ι_norm y)) :=
    Φ.pullback ι_norm C (fun y j => by simpa [ι_norm, Φ.right_inv] using hC y j)
  rcases hC_norm with ⟨C₁, hC₁sz, hC₁comp⟩
  have hw₁'_ne : w₁' ≠ 0 := by
    intro h; rcases ha3' with h3 | h7
    · simp [h] at h3
    · simp [h] at h7
  have hne' : w₁' ≠ w₂' := by
    intro h; rw [h] at ha3'; exact hna3' ha3'
  have finish : ∀ (ι_can : Vec 6 →ₗ[ZMod 2] Vec 8),
      Function.Injective ι_can →
      (∀ y, dotProduct w₁' (ι_can y) = 0) → (∀ y, dotProduct w₂' (ι_can y) = 0) →
      w₂' ≠ 0 →
      (∀ C' : MCCircuit 6 4, C'.computes (fun j y => truncMul4 j (ι_can y)) → 6 ≤ C'.mcSize) →
      6 ≤ C.mcSize := by
    intro ι_can hinj_can hco1 hco2 hw₂'_ne hbound
    have hrng : LinearMap.range ι_can = LinearMap.range ι_norm :=
      range_eq_of_injective_orth2 hw₁'_ne hw₂'_ne hne' ι_can ι_norm hinj_can hinj_norm hco1 hco2 ho1' ho2'
    rcases circuit_change_embedding ι_norm ι_can (le_of_eq hrng) C₁ hC₁comp with ⟨C₂, hC₂sz, hC₂comp⟩
    have := hbound C₂ hC₂comp; omega
  rcases hnorm with ⟨β, hβ⟩ | h2t | ⟨opt, hopt⟩ | ⟨r, hr⟩
  · rcases mc_trunc4_a1_type1_inter_a3_orth β w₁' ha3' with ⟨ι_can, hi, ho1c, ho2c, hb⟩
    refine finish ι_can hi ho1c (fun y => by dsimp only [w₂']; rw [hβ]; exact ho2c y)
      (by dsimp only [w₂']; rw [hβ]; intro h; have := congr_fun h 1; simp [repA1Type1] at this) hb
  · rcases mc_trunc4_a1_type2_inter_a3_orth w₁' ha3' with ⟨ι_can, hi, ho1c, ho2c, hb⟩
    refine finish ι_can hi ho1c (fun y => by dsimp only [w₂']; rw [h2t]; exact ho2c y)
      (by dsimp only [w₂']; rw [h2t]; intro h; have := congr_fun h 1; simp [repA1Type2] at this) hb
  · rcases mc_trunc4_a2_inter_a3_orth opt w₁' ha3' with ⟨ι_can, hi, ho1c, ho2c, hb⟩
    refine finish ι_can hi ho1c (fun y => by dsimp only [w₂']; rw [hopt]; exact ho2c y)
      (by dsimp only [w₂']; rw [hopt]; intro h; have := congr_fun h 2; fin_cases opt <;> simp [repA2] at this) hb
  · exfalso; apply hna3'; left
    dsimp only [w₂']; rw [hr]; fin_cases r <;> rfl

/-! ### Part 4.2: Universal `𝔽₂⁵` Parity Obstruction (Cond A) & Analytic `MC ≥ 6` on ALL `320` `(outer rep, inner normal)` Pairs with `w 6 = 1` -/

/-- Hamming weight of a vector in `𝔽₂⁵`. -/
def hammingWt5 (v : Vec 5) : ℕ :=
  (Finset.univ.filter (fun i : Fin 5 => v i ≠ 0)).card

lemma matrix_rank_sum_le_two_mul_wt {n : ℕ} (W : Fin 5 → Matrix (Fin n) (Fin n) (ZMod 2))
    (hWrk : ∀ t : Fin 5, (W t).rank ≤ 2) (v : Vec 5) :
    (∑ t : Fin 5, v t • W t).rank ≤ 2 * hammingWt5 v := by
  have hgen : ∀ s : Finset (Fin 5),
      (∑ t ∈ s, v t • W t).rank ≤ 2 * (s.filter (fun i => v i ≠ 0)).card := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have h0 : LinearMap.range (0 : Matrix (Fin n) (Fin n) (ZMod 2)).mulVecLin = ⊥ := by
        ext y; simp
      simp only [Finset.sum_empty, Finset.filter_empty, Finset.card_empty, mul_zero, Nat.le_zero]
      rw [Matrix.rank, h0, finrank_bot]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.filter_cons]
      by_cases hva : v a = 0
      · simp only [hva, zero_smul, zero_add, ne_eq, not_true_eq_false, ↓reduceIte]; exact ih
      · simp only [hva, ne_eq, not_false_eq_true, ↓reduceIte, Finset.card_cons]
        simp only [ne_eq] at ih
        have hstep := matrix_rank_add_le (v a • W a) (∑ t ∈ s, v t • W t)
        have hva1 : v a = 1 := (zmod2_eq_zero_or_one (v a)).resolve_left hva
        have ha2 : (v a • W a).rank ≤ 2 := by rw [hva1, one_smul]; exact hWrk a
        omega
  exact hgen Finset.univ

/-- No four distinct weight-4 vectors in `𝔽₂⁵` can form an additive square `{x, x+u, y, y+u}`! -/
lemma no_four_wt4_square (x y u : Vec 5) (hu : u ≠ 0) (hxy : x ≠ y) (hxyu : x ≠ y + u)
    (hx : hammingWt5 x = 4) (hxu : hammingWt5 (x + u) = 4)
    (hy : hammingWt5 y = 4) (hyu : hammingWt5 (y + u) = 4) : False := by
  have unique_zero : ∀ z : Vec 5, hammingWt5 z = 4 →
      ∃ i₀ : Fin 5, z = fun t => if t = i₀ then 0 else 1 := by
    intro z hz
    have hcard0 : (Finset.univ.filter (fun i : Fin 5 => z i = 0)).card = 1 := by
      have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (p := fun i : Fin 5 => z i = 0) (f := fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
      change (Finset.univ.filter (fun i : Fin 5 => z i = 0)).card + hammingWt5 z = 5 at htot
      omega
    rcases Finset.card_eq_one.mp hcard0 with ⟨i₀, hi₀⟩
    refine ⟨i₀, ?_⟩
    ext t; by_cases ht : t = i₀
    · subst ht
      have hmem : t ∈ Finset.univ.filter (fun i : Fin 5 => z i = 0) := by rw [hi₀]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simp [hmem]
    · have hnot : t ∉ Finset.univ.filter (fun i : Fin 5 => z i = 0) := by rw [hi₀]; simp [ht]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have h1 : z t = 1 := (zmod2_eq_zero_or_one (z t)).resolve_left hnot
      simp [ht, h1]
  rcases unique_zero x hx with ⟨ix, hxe⟩
  rcases unique_zero (x + u) hxu with ⟨ixu, hxue⟩
  rcases unique_zero y hy with ⟨iy, hye⟩
  rcases unique_zero (y + u) hyu with ⟨iyu, hyue⟩
  have hiy_ne : iy ≠ iyu := by
    intro h; apply hu; ext t
    have h1 := congr_fun hye t; have h2 := congr_fun hyue t
    simp only [Pi.add_apply, h] at h1 h2
    calc u t = y t + (y t + u t) := by rw [← add_assoc, zmod2_add_self, zero_add]
      _ = 0 := by rw [h2, h1, zmod2_add_self]
  have huy : u iy = 1 := by
    have h1 := congr_fun hye iy; have h2 := congr_fun hyue iy
    simp only [Pi.add_apply, ↓reduceIte, hiy_ne] at h1 h2
    rw [h1, zero_add] at h2; exact h2
  have hux : u iy = (if iy = ix then (0 : ZMod 2) else 1) + (if iy = ixu then 0 else 1) := by
    have h1 := congr_fun hxe iy; have h2 := congr_fun hxue iy
    simp only [Pi.add_apply] at h1 h2
    calc u iy = x iy + (x iy + u iy) := by rw [← add_assoc, zmod2_add_self, zero_add]
      _ = _ := by rw [h2, h1]
  by_cases h1 : iy = ix
  · apply hxy; rw [hxe, hye, h1]
  · by_cases h2 : iy = ixu
    · apply hxyu; ext t
      have hyx : y = x + u := by rw [hye, hxue, h2]
      rw [hyx]; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
    · simp only [h1, h2, ↓reduceIte, zmod2_add_self] at hux
      rw [huy] at hux; exact absurd hux (by decide)

/-- **Universal `𝔽₂⁵` Parity Obstruction (`ker5_no_condA`):**
In `ker(p) ⊂ 𝔽₂⁵` (`p ≠ 0`), if `u ∈ ker(p) \ {0}` is the UNIQUE possible weight-1 vector
(`∀ i, p i = 0 → e_i = u`), then there CANNOT exist two distinct cosets `{x, x+u}`, `{y, y+u}`
in `ker(p)` whose 4 elements all have Hamming weight `≥ 3`! -/
lemma ker5_no_condA (p u x y : Vec 5) (hu : u ≠ 0)
    (hpu : dotProduct p u = 0) (hpx : dotProduct p x = 0) (hpy : dotProduct p y = 0)
    (huniq1 : ∀ i : Fin 5, p i = 0 → Pi.single i 1 = u)
    (hxy : x ≠ y) (hxyu : x ≠ y + u)
    (hx : 3 ≤ hammingWt5 x) (hxu : 3 ≤ hammingWt5 (x + u))
    (hy : 3 ≤ hammingWt5 y) (hyu : 3 ≤ hammingWt5 (y + u)) : False := by
  -- Helper: if p ⬝ᵥ z = 0 and p j = 1 for all j ∈ s (with z j = 0 outside s), then wt z is even!
  have wt_even_of_sum_zero : ∀ z : Vec 5, (∑ i : Fin 5, z i) = 0 → Even (hammingWt5 z) := by
    intro z hsum
    have hmod : ((hammingWt5 z : ℕ) : ZMod 2) = 0 := by
      unfold hammingWt5
      have hcast : ((Finset.univ.filter (fun i : Fin 5 => z i ≠ 0)).card : ZMod 2) = ∑ i : Fin 5, z i := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin 5 => z i ≠ 0)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => z i ≠ 0), z i =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin 5 => z i ≠ 0), (1 : ZMod 2) :=
          Finset.sum_congr rfl fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact (zmod2_eq_zero_or_one (z i)).resolve_left hi
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => ¬ z i ≠ 0), z i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
        rw [h1, h0, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcast, hsum]
    have hdvd : 2 ∣ hammingWt5 z := (ZMod.natCast_eq_zero_iff (hammingWt5 z) 2).mp hmod
    rcases hdvd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  by_cases hex0 : ∃ i₀ : Fin 5, p i₀ = 0
  · -- Case 1: some p i₀ = 0 → u = e_{i₀}, and p j = 1 for all j ≠ i₀!
    rcases hex0 with ⟨i₀, hi₀⟩
    have hue : u = Pi.single i₀ 1 := (huniq1 i₀ hi₀).symm
    have hp_ne : ∀ j : Fin 5, j ≠ i₀ → p j = 1 := by
      intro j hj
      rcases zmod2_eq_zero_or_one (p j) with h0 | h1
      · exfalso
        have heq := (huniq1 j h0).trans hue
        have := congr_fun heq j
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hj] at this
      · exact h1
    -- Any z ∈ ker(p) with 3 ≤ wt z and 3 ≤ wt (z + e_{i₀}) must have z j = 1 for all j ≠ i₀!
    have forced : ∀ z : Vec 5, dotProduct p z = 0 → 3 ≤ hammingWt5 z → 3 ≤ hammingWt5 (z + u) →
        ∀ j : Fin 5, j ≠ i₀ → z j = 1 := by
      intro z hpz hz hzu
      let z₀ : Vec 5 := fun j => if j = i₀ then 0 else z j
      have hz₀_eq : z₀ = z ∨ z₀ = z + u := by
        rcases zmod2_eq_zero_or_one (z i₀) with h0 | h1
        · left; ext j; by_cases hj : j = i₀
          · subst hj; simp [z₀, h0]
          · simp [z₀, hj]
        · right; ext j; by_cases hj : j = i₀
          · subst hj; simp [z₀, hue, h1, zmod2_add_self]
          · simp [z₀, hue, hj]
      have hz₀_wt3 : 3 ≤ hammingWt5 z₀ := by rcases hz₀_eq with h | h <;> rwa [h]
      have hz₀_sum : ∑ j : Fin 5, z₀ j = 0 := by
        have hdot : ∑ j : Fin 5, p j * z j = ∑ j : Fin 5, z₀ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = i₀
          · subst hj; simp [z₀, hi₀]
          · simp [z₀, hj, hp_ne j hj]
        rw [← hdot]; exact hpz
      have hz₀_ev := wt_even_of_sum_zero z₀ hz₀_sum
      have hz₀_le4 : hammingWt5 z₀ ≤ 4 := by
        have hsub : Finset.univ.filter (fun j : Fin 5 => z₀ j ≠ 0) ⊆ Finset.univ.erase i₀ := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
          intro hji; subst hji; simp [z₀] at hj
        have := Finset.card_le_card hsub
        simpa [hammingWt5] using this
      have hz₀_eq4 : hammingWt5 z₀ = 4 := by
        rcases hz₀_ev with ⟨k, hk⟩; omega
      have hset_eq : Finset.univ.filter (fun j : Fin 5 => z₀ j ≠ 0) = Finset.univ.erase i₀ := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
          intro hji; subst hji; simp [z₀] at hj
        · simpa [hammingWt5] using le_of_eq hz₀_eq4.symm
      intro j hj
      have hmem : j ∈ Finset.univ.filter (fun t : Fin 5 => z₀ t ≠ 0) := by
        rw [hset_eq]; exact Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z₀, hj, ↓reduceIte] at hmem
      exact (zmod2_eq_zero_or_one (z j)).resolve_left hmem
    have hfx := forced x hpx hx hxu
    have hfy := forced y hpy hy hyu
    rcases zmod2_eq_zero_or_one (x i₀) with hx0 | hx1 <;> rcases zmod2_eq_zero_or_one (y i₀) with hy0 | hy1
    · apply hxy; ext j; by_cases hj : j = i₀
      · subst hj; rw [hx0, hy0]
      · rw [hfx j hj, hfy j hj]
    · apply hxyu; ext j; by_cases hj : j = i₀
      · subst hj; simp [hue, hx0, hy1, zmod2_add_self]
      · simp [hue, hj, hfx j hj, hfy j hj]
    · apply hxyu; ext j; by_cases hj : j = i₀
      · subst hj; simp [hue, hx1, hy0]
      · simp [hue, hj, hfx j hj, hfy j hj]
    · apply hxy; ext j; by_cases hj : j = i₀
      · subst hj; rw [hx1, hy1]
      · rw [hfx j hj, hfy j hj]
  · -- Case 2: p i = 1 for all i → every vector in ker(p) has even weight, so 3 ≤ wt → wt = 4 → `no_four_wt4_square`!
    push Not at hex0
    have hp1 : ∀ i : Fin 5, p i = 1 := fun i => (zmod2_eq_zero_or_one (p i)).resolve_left (hex0 i)
    have to_wt4 : ∀ z : Vec 5, dotProduct p z = 0 → 3 ≤ hammingWt5 z → hammingWt5 z = 4 := by
      intro z hpz hwt3
      have hsum : ∑ i : Fin 5, z i = 0 := by simpa [dotProduct, hp1] using hpz
      have hev := wt_even_of_sum_zero z hsum
      have hle5 : hammingWt5 z ≤ 5 := by
        simpa [hammingWt5] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin 5 => z i ≠ 0))
      rcases hev with ⟨k, hk⟩; omega
    have hpxu : dotProduct p (x + u) = 0 := by rw [dotProduct_add, hpx, hpu, add_zero]
    have hpyu : dotProduct p (y + u) = 0 := by rw [dotProduct_add, hpy, hpu, add_zero]
    exact no_four_wt4_square x y u hu hxy hxyu
      (to_wt4 x hpx hx) (to_wt4 (x + u) hpxu hxu) (to_wt4 y hpy hy) (to_wt4 (y + u) hpyu hyu)

/-- **Universal Depth-1 `qMC ≥ 6` Obstruction (`not_qmc5_of_condA`):**
If `F : Fin 4 → BFun n` is quadratic with `outDim F = 4`, unique rank-`≤ 2` nonzero combination `c₀`,
and two distinct cosets `{a, a + c₀}`, `{b, b + c₀}` all having polar rank `≥ 6`, then `¬ HasDepth1QMC F 5`! -/
theorem not_qmc5_of_condA {n : ℕ} {F : Fin 4 → BFun n}
    (hF : ∀ j, IsQuad (F j))
    (hli : LinearIndependent (ZMod 2) (fun j : Fin 4 => polarMat (F j)))
    (c₀ a b : Fin 4 → ZMod 2) (hc₀ : c₀ ≠ 0) (hab : a ≠ b) (habc : a ≠ b + c₀)
    (huniq : ∀ c : Fin 4 → ZMod 2, c ≠ 0 → c ≠ c₀ → 4 ≤ (∑ j : Fin 4, c j • polarMat (F j)).rank)
    (ha6 : 6 ≤ (∑ j : Fin 4, a j • polarMat (F j)).rank)
    (hac6 : 6 ≤ (∑ j : Fin 4, (a + c₀) j • polarMat (F j)).rank)
    (hb6 : 6 ≤ (∑ j : Fin 4, b j • polarMat (F j)).rank)
    (hbc6 : 6 ≤ (∑ j : Fin 4, (b + c₀) j • polarMat (F j)).rank) :
    ¬ HasDepth1QMC F 5 := by
  intro hqmc
  rw [hasDepth1QMC_iff_polarMat_span hF] at hqmc
  rcases hqmc with ⟨u, v, huv⟩
  let W : Fin 5 → Matrix (Fin n) (Fin n) (ZMod 2) := fun t => wedgeMat (u t) (v t)
  have hWrk : ∀ t : Fin 5, (W t).rank ≤ 2 := fun t => wedgeMat_rank_le_two (u t) (v t)
  have hexB : ∀ j : Fin 4, ∃ coeff : Vec 5, polarMat (F j) = ∑ t : Fin 5, coeff t • W t := by
    intro j
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ZMod 2)).mp (huv j) with ⟨coeff, hcoeff⟩
    exact ⟨coeff, hcoeff.symm⟩
  choose B hB using hexB
  let L : (Fin 4 → ZMod 2) →ₗ[ZMod 2] Vec 5 :=
    { toFun := fun c t => ∑ j : Fin 4, c j * B j t
      map_add' := fun c₁ c₂ => by ext t; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hL_sum : ∀ c : Fin 4 → ZMod 2,
      (∑ j : Fin 4, c j • polarMat (F j)) = ∑ t : Fin 5, (L c t) • W t := by
    intro c
    calc ∑ j : Fin 4, c j • polarMat (F j)
        = ∑ j : Fin 4, c j • (∑ t : Fin 5, B j t • W t) :=
          Finset.sum_congr rfl fun j _ => by rw [hB j]
      _ = ∑ t : Fin 5, (∑ j : Fin 4, c j * B j t) • W t := by
          simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]; exact Finset.sum_comm
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : ∑ j : Fin 4, c j • polarMat (F j) = 0 := by rw [hL_sum c, hc]; simp
    ext j; exact (Fintype.linearIndependent_iff.mp hli) c h0 j
  -- Range L is a 4-dimensional subspace of Vec 5, so there exists nonzero p ∈ Vec 5 orthogonal to Range L!
  have hker_dual : ∃ p : Vec 5, p ≠ 0 ∧ ∀ c : Fin 4 → ZMod 2, dotProduct p (L c) = 0 := by
    let T : Vec 5 →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
      { toFun := fun p j => dotProduct p (B j)
        map_add' := fun p₁ p₂ => by ext j; simp [add_dotProduct]
        map_smul' := fun r p => by ext j; simp [smul_dotProduct] }
    have hdim := LinearMap.finrank_range_add_finrank_ker T
    have hrng_le : Module.finrank (ZMod 2) (LinearMap.range T) ≤ 4 := by
      calc Module.finrank (ZMod 2) (LinearMap.range T)
          ≤ Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := Submodule.finrank_le _
        _ = 4 := by simp
    have hdom : Module.finrank (ZMod 2) (Vec 5) = 5 := by simp
    have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker T) := by omega
    have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨p, hpker, hpne⟩
    refine ⟨p, hpne, fun c => ?_⟩
    have hpB : ∀ j : Fin 4, dotProduct p (B j) = 0 := fun j => congr_fun hpker j
    calc dotProduct p (L c) = ∑ t : Fin 5, p t * (∑ j : Fin 4, c j * B j t) := rfl
      _ = ∑ j : Fin 4, c j * (dotProduct p (B j)) := by
          simp only [dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hpB j, mul_zero]
  rcases hker_dual with ⟨p, hpne, hpL⟩
  -- Moreover, Range L = ker (dotProduct p), since both have finrank 4!
  let φ : Vec 5 →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => dotProduct p x
      map_add' := dotProduct_add p
      map_smul' := fun r x => by simp [dotProduct_smul] }
  have hrange_eq_ker : LinearMap.range L = LinearMap.ker φ := by
    have hle : LinearMap.range L ≤ LinearMap.ker φ := by rintro _ ⟨c, rfl⟩; exact hpL c
    have hfinL : Module.finrank (ZMod 2) (LinearMap.range L) = 4 := by
      rw [LinearMap.finrank_range_of_inj hL_inj]; simp
    have hsurj : Function.Surjective φ := by
      have hex : ∃ i₀ : Fin 5, p i₀ = 1 := by
        by_contra h; push Not at h; apply hpne; ext i
        rcases zmod2_eq_zero_or_one (p i) with h0 | h1; exact h0; exact (h i h1).elim
      rcases hex with ⟨i₀, hi₀⟩
      intro r; refine ⟨r • Pi.single i₀ 1, ?_⟩
      simp [φ, dotProduct_single, hi₀]
    have hfinK : Module.finrank (ZMod 2) (LinearMap.ker φ) = 4 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h1
      have h5 : Module.finrank (ZMod 2) (Vec 5) = 5 := by simp
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  -- Check that every i with p i = 0 satisfies e_i = L c₀!
  have huniq1 : ∀ i : Fin 5, p i = 0 → Pi.single i 1 = L c₀ := by
    intro i hpi
    have hmem : Pi.single i (1 : ZMod 2) ∈ LinearMap.range L := by
      rw [hrange_eq_ker]; simp [φ, LinearMap.mem_ker, dotProduct_single, hpi]
    rcases hmem with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hc
      exact absurd (congr_fun hc i) (by simp)
    have hwt1 : hammingWt5 (L c) = 1 := by
      rw [hc]
      have hf : Finset.univ.filter (fun t : Fin 5 => (Pi.single i (1 : ZMod 2) : Vec 5) t ≠ 0) = {i} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases ht : t = i
        · subst ht; simp
        · simp [ht]
      unfold hammingWt5; rw [hf]; exact Finset.card_singleton i
    have hrk2 : (∑ j : Fin 4, c j • polarMat (F j)).rank ≤ 2 := by
      rw [hL_sum c]; have := matrix_rank_sum_le_two_mul_wt W hWrk (L c); omega
    have hcc0 : c = c₀ := by
      by_contra hne; have := huniq c hc_ne hne; omega
    rw [← hc, hcc0]
  have wt_ge3 : ∀ c : Fin 4 → ZMod 2, 6 ≤ (∑ j : Fin 4, c j • polarMat (F j)).rank → 3 ≤ hammingWt5 (L c) := by
    intro c h6
    rw [hL_sum c] at h6
    have := matrix_rank_sum_le_two_mul_wt W hWrk (L c); omega
  exact ker5_no_condA p (L c₀) (L a) (L b)
    (fun h => hc₀ (hL_inj (h.trans (map_zero L).symm)))
    (hpL c₀) (hpL a) (hpL b) huniq1
    (fun h => hab (hL_inj h))
    (fun h => habc (hL_inj (by rwa [map_add])))
    (wt_ge3 a ha6)
    (by rw [← map_add]; exact wt_ge3 (a + c₀) hac6)
    (wt_ge3 b hb6)
    (by rw [← map_add]; exact wt_ge3 (b + c₀) hbc6)

/-- Canonical embedding of the 5 `a₃`-orbit hyperplanes `H_r = {repA3 r ⬝ᵥ x = 0}` into `Vec 8`. -/
def embedA3 (r : Fin 5) : Vec 7 →ₗ[ZMod 2] Vec 8 where
  toFun v :=
    let a₃ : ZMod 2 :=
      match r.val with
      | 0 => 0
      | 1 => v 3
      | 2 => v 4
      | 3 => v 5
      | _ => v 6
    ![v 0, v 1, v 2, a₃, v 3, v 4, v 5, v 6]
  map_add' v₁ v₂ := by ext i; fin_cases i <;> fin_cases r <;> simp
  map_smul' c v := by ext i; fin_cases i <;> fin_cases r <;> simp

lemma embedA3_inj (r : Fin 5) : Function.Injective (embedA3 r) := by
  intro v₁ v₂ h
  ext i; fin_cases i
  · exact congr_fun h 0
  · exact congr_fun h 1
  · exact congr_fun h 2
  · exact congr_fun h 4
  · exact congr_fun h 5
  · exact congr_fun h 6
  · exact congr_fun h 7

lemma embedA3_orth (r : Fin 5) (v : Vec 7) : dotProduct (repA3 r) (embedA3 r v) = 0 := by
  fin_cases r <;> simp [repA3, embedA3, dotProduct, Fin.sum_univ_eight, zmod2_add_self]

/-- Exact 6×6 inverse for the 4 full-rank matrices `polarMat (c₀•c₀ + c₁•c₁ + c₂)` on `Vec 6`! -/
lemma trunc4_c2_rk6_inv (c₀ c₁ : ZMod 2) :
    Matrix.of
      ![![0, 0, 0, 0, 0, 1],
        ![0, 0, 0, 0, 1, c₁],
        ![0, 0, 0, 1, c₁, c₀ + c₁],
        ![0, 0, 1, 0, 0, 0],
        ![0, 1, c₁, 0, 0, 0],
        ![1, c₁, c₀ + c₁, 0, 0, 0]] *
    Matrix.of
      ![![0, 0, 0, c₀, c₁, 1],
        ![0, 0, 0, c₁, 1, 0],
        ![0, 0, 0, 1, 0, 0],
        ![c₀, c₁, 1, 0, 0, 0],
        ![c₁, 1, 0, 0, 0, 0],
        ![1, 0, 0, 0, 0, 0]] =
    (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) := by
  revert c₀ c₁; decide

lemma trunc4_c2_polarMat_eq (c₀ c₁ : ZMod 2) :
    c₀ • polarMat (fun x : Vec 6 => x 0 * x 3) +
    c₁ • polarMat (fun x : Vec 6 => x 0 * x 4 + x 1 * x 3) +
    polarMat (fun x : Vec 6 => x 0 * x 5 + x 1 * x 4 + x 2 * x 3) =
    Matrix.of
      ![![0, 0, 0, c₀, c₁, 1],
        ![0, 0, 0, c₁, 1, 0],
        ![0, 0, 0, 1, 0, 0],
        ![c₀, c₁, 1, 0, 0, 0],
        ![c₁, 1, 0, 0, 0, 0],
        ![1, 0, 0, 0, 0, 0]] := by
  revert c₀ c₁; decide

/-- **Analytic Codim-2 Theorem for ALL `320` `(outer rep, inner normal)` Pairs with `w 6 = 1` (`mc_trunc4_a3_inter_k6_ge_6`):**
For EVERY `a₃`-orbit rep `r : Fin 5` and EVERY hyperplane `b₃ = k ⬝ᵥ x` (`k : Vec 6`),
the 6-variable restriction of `truncMul4` has unrestricted **`MC ≥ 6`**!
(100% analytical via `not_qmc5_of_condA` + `slack1_rigidity_d_le_4`!) -/
theorem mc_trunc4_a3_inter_k6_ge_6 (r : Fin 5) (k : Vec 6) :
    let ι : Vec 6 →ₗ[ZMod 2] Vec 7 :=
      { toFun := fun x => ![x 0, x 1, x 2, x 3, x 4, x 5, dotProduct k x]
        map_add' := fun x₁ x₂ => by ext i; fin_cases i <;> simp [dotProduct_add]
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
    ∀ C : MCCircuit 6 4, C.computes (fun j x => truncMul4 j (embedA3 r (ι x))) → 6 ≤ C.mcSize := by
  intro ι C hC
  let F : Fin 4 → BFun 6 := fun j x => truncMul4 j (embedA3 r (ι x))
  have hFq : ∀ j : Fin 4, IsQuad (F j) := fun j => by
    simpa only [zero_add, LinearMap.comp_apply] using isQuad_comp_affine 0 ((embedA3 r).comp ι) (truncMul4_isQuad j)
  -- Explicit formulas for F 0, F 1, F 2 on Vec 6 (completely independent of r and k!):
  have hF0 : F 0 = fun x : Vec 6 => x 0 * x 3 := by ext x; simp [F, truncMul4, embedA3, ι]
  have hF1 : F 1 = fun x : Vec 6 => x 0 * x 4 + x 1 * x 3 := by ext x; simp [F, truncMul4, embedA3, ι]
  have hF2 : F 2 = fun x : Vec 6 => x 0 * x 5 + x 1 * x 4 + x 2 * x 3 := by
    ext x; simp [F, truncMul4, embedA3, ι]
  -- On indices {1, 2, 4, 5}, x 0 = 0 and x 3 = 0, so F 3 x = x 1 * x 5 + x 2 * x 4!
  have hF3_block : ∀ i j : Fin 6, i ≠ 0 → i ≠ 3 → j ≠ 0 → j ≠ 3 →
      polarMat (F 3) i j = polarMat (fun x : Vec 6 => x 1 * x 5 + x 2 * x 4) i j := by
    intro i j hi0 hi3 hj0 hj3
    have hpt : ∀ x : Vec 6, x 0 = 0 → x 3 = 0 → F 3 x = x 1 * x 5 + x 2 * x 4 := by
      intro x hx0 hx3
      fin_cases r <;> simp [F, truncMul4, embedA3, ι, hx0, hx3]
    simp only [polarMat, polarForm]
    rw [hpt 0 rfl rfl,
      hpt (Pi.single i 1) (Pi.single_eq_of_ne hi0.symm _) (Pi.single_eq_of_ne hi3.symm _),
      hpt (Pi.single j 1) (Pi.single_eq_of_ne hj0.symm _) (Pi.single_eq_of_ne hj3.symm _),
      hpt (Pi.single i 1 + Pi.single j 1)
        (by simp [Pi.single_eq_of_ne hi0.symm, Pi.single_eq_of_ne hj0.symm])
        (by simp [Pi.single_eq_of_ne hi3.symm, Pi.single_eq_of_ne hj3.symm])]
  -- 1. Linear independence of polarMat (F 0..3) → outDim F = 4!
  have hli : LinearIndependent (ZMod 2) (fun j : Fin 4 => polarMat (F j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc3 : c 3 = 0 := by
      have h := congr_fun (congr_fun hc 1) 5
      simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply, hF0, hF1, hF2, hF3_block 1 5 (by decide) (by decide) (by decide) (by decide)] at h
      simpa [polarMat, polarForm] using h
    have hc2 : c 2 = 0 := by
      have h := congr_fun (congr_fun hc 1) 4
      simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply, hc3, zero_mul, add_zero, hF0, hF1, hF2] at h
      simpa [polarMat, polarForm] using h
    have hc1 : c 1 = 0 := by
      have h := congr_fun (congr_fun hc 1) 3
      simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply, hc2, hc3, zero_mul, add_zero, hF0, hF1] at h
      simpa [polarMat, polarForm] using h
    have hc0 : c 0 = 0 := by
      have h := congr_fun (congr_fun hc 0) 3
      simp only [Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply, hc1, hc2, hc3, zero_mul, add_zero, hF0] at h
      simpa [polarMat, polarForm] using h
    intro j; fin_cases j <;> assumption
  have hout : outDim F = 4 := by
    unfold outDim; rw [finrank_span_eq_card hli, Fintype.card_fin]
  -- 2. Unique rank-≤ 2 element is c₀ = ![1, 0, 0, 0] via 3 explicit pf4 witnesses!
  have huniq : ∀ c : Fin 4 → ZMod 2, c ≠ 0 → c ≠ ![1, 0, 0, 0] →
      4 ≤ (∑ j : Fin 4, c j • polarMat (F j)).rank := by
    intro c hcne hne0
    let M := ∑ j : Fin 4, c j • polarMat (F j)
    have hMdiag : ∀ i, M i i = 0 := fun i => by
      simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [polarMat_diag, mul_zero]
    have hMsym : ∀ i j, M i j = M j i := fun i j => by
      simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsym_t : polarMat (F t) i j = polarMat (F t) j i :=
        congr_fun (congr_fun (polarMat_transpose (F t)) j) i
      rw [hsym_t]
    rcases zmod2_eq_zero_or_one (c 3) with hc3 | hc3
    · rcases zmod2_eq_zero_or_one (c 2) with hc2 | hc2
      · have hc1 : c 1 = 1 := by
          rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
          · exfalso
            rcases zmod2_eq_zero_or_one (c 0) with h0 | h0
            · apply hcne; ext j; fin_cases j <;> assumption
            · apply hne0; ext j; fin_cases j <;> assumption
          · exact h1
        have hpf : pf4 M 0 1 3 4 = 1 := by
          simp [pf4, M, Fin.sum_univ_four, hc3, hc2, hc1, hF0, hF1, polarMat, polarForm]
        exact pf4_eq_one_imp_rank_ge_4 M hMdiag hMsym 0 1 3 4 hpf
      · have hpf : pf4 M 0 1 4 5 = 1 := by
          simp [pf4, M, Fin.sum_univ_four, hc3, hc2, hF0, hF1, hF2, polarMat, polarForm]
        exact pf4_eq_one_imp_rank_ge_4 M hMdiag hMsym 0 1 4 5 hpf
    · have hpf : pf4 M 1 2 4 5 = 1 := by
        simp only [pf4, M, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          hc3, one_mul, hF0, hF1, hF2,
          hF3_block 1 2 (by decide) (by decide) (by decide) (by decide),
          hF3_block 4 5 (by decide) (by decide) (by decide) (by decide),
          hF3_block 1 4 (by decide) (by decide) (by decide) (by decide),
          hF3_block 2 5 (by decide) (by decide) (by decide) (by decide),
          hF3_block 1 5 (by decide) (by decide) (by decide) (by decide),
          hF3_block 2 4 (by decide) (by decide) (by decide) (by decide)]
        simp [polarMat, polarForm]
      exact pf4_eq_one_imp_rank_ge_4 M hMdiag hMsym 1 2 4 5 hpf
  -- 3. All four masks ![c₀, c₁, 1, 0] have exact polar rank 6!
  have hrk6 : ∀ c₀ c₁ : ZMod 2,
      6 ≤ (∑ j : Fin 4, (![c₀, c₁, 1, 0] : Fin 4 → ZMod 2) j • polarMat (F j)).rank := by
    intro c₀ c₁
    let M : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
      ∑ j : Fin 4, (![c₀, c₁, 1, 0] : Fin 4 → ZMod 2) j • polarMat (F j)
    have hMeq : M = Matrix.of
        ![![0, 0, 0, c₀, c₁, 1],
          ![0, 0, 0, c₁, 1, 0],
          ![0, 0, 0, 1, 0, 0],
          ![c₀, c₁, 1, 0, 0, 0],
          ![c₁, 1, 0, 0, 0, 0],
          ![1, 0, 0, 0, 0, 0]] := by
      have hM0 : M = c₀ • polarMat (F 0) + c₁ • polarMat (F 1) + polarMat (F 2) := by
        simp [M, Fin.sum_univ_four]
      rw [hM0, hF0, hF1, hF2]
      exact trunc4_c2_polarMat_eq c₀ c₁
    let T : Matrix (Fin 6) (Fin 6) (ZMod 2) := Matrix.of
      ![![0, 0, 0, 0, 0, 1],
        ![0, 0, 0, 0, 1, c₁],
        ![0, 0, 0, 1, c₁, c₀ + c₁],
        ![0, 0, 1, 0, 0, 0],
        ![0, 1, c₁, 0, 0, 0],
        ![1, c₁, c₀ + c₁, 0, 0, 0]]
    have hTM : T * M = 1 := by rw [hMeq]; exact trunc4_c2_rk6_inv c₀ c₁
    have hinjM : Function.Injective M.mulVecLin := by
      intro x₁ x₂ h
      have h1 : M.mulVec x₁ = M.mulVec x₂ := h
      calc x₁ = (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).mulVec x₁ := (Matrix.one_mulVec x₁).symm
        _ = (T * M).mulVec x₁ := by rw [hTM]
        _ = T.mulVec (M.mulVec x₁) := by rw [Matrix.mulVec_mulVec]
        _ = T.mulVec (M.mulVec x₂) := by rw [h1]
        _ = (T * M).mulVec x₂ := by rw [← Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).mulVec x₂ := by rw [hTM]
        _ = x₂ := Matrix.one_mulVec x₂
    have hrank6 : M.rank = 6 := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hinjM]; simp
    exact le_of_eq hrank6.symm
  -- 4. Apply `not_qmc5_of_condA` + `slack1_rigidity_d_le_4`!
  have hnot5 : ¬ HasDepth1QMC F 5 := by
    have h10 : (![0, 0, 1, 0] + ![1, 0, 0, 0] : Fin 4 → ZMod 2) = ![1, 0, 1, 0] := by decide
    have h11 : (![0, 1, 1, 0] + ![1, 0, 0, 0] : Fin 4 → ZMod 2) = ![1, 1, 1, 0] := by decide
    refine not_qmc5_of_condA hFq hli ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 1, 1, 0]
      (by decide) (by decide) (by decide) huniq
      (hrk6 0 0) ?_ (hrk6 0 1) ?_
    · rw [h10]; exact hrk6 1 0
    · rw [h11]; exact hrk6 1 1
  by_contra hlt
  have hq5 := slack1_rigidity_d_le_4 hFq (by omega) C hC (by omega)
  rw [hout] at hq5
  exact hnot5 hq5

/-- **Theorem 4C (`mc_trunc4_a3_ge_7`):**
ALL 5 `a₃`-orbit hyperplanes (`a₃ = 0`, `a₃ = b₀`, `a₃ = b₁`, `a₃ = b₂`, `a₃ = b₃`)
have unrestricted **`MC ≥ 7`**! -/
theorem mc_trunc4_a3_ge_7 (r : Fin 5) (C : MCCircuit 7 4)
    (hC : C.computes (fun j v => truncMul4 j (embedA3 r v))) : 7 ≤ C.mcSize := by
  let F : Fin 4 → BFun 7 := fun j v => truncMul4 j (embedA3 r v)
  have hFq : ∀ j : Fin 4, IsQuad (F j) := fun j => by
    simpa only [zero_add] using isQuad_comp_affine 0 (embedA3 r) (truncMul4_isQuad j)
  -- Every non-trivial hyperplane w ∉ span{e₀, e₃} inside Vec 7 has MC ≥ 6!
  have hH : ∀ (w : Vec 7), w ≠ 0 →
      w ∉ Submodule.span (ZMod 2) ({Pi.single 0 1, Pi.single 3 1} : Set (Vec 7)) →
      ∀ (x₀ : Vec 7) (ι : Vec 6 →ₗ[ZMod 2] Vec 7),
        Function.Injective ι → (∀ y, dotProduct w (ι y) = 0) →
        ∀ C' : MCCircuit 6 4, C'.computes (fun j y => F j (x₀ + ι y)) → 6 ≤ C'.mcSize := by
    intro w hw hnot x₀ ι hinj horth C' hC'
    rcases circuit_drop_shift_of_isQuad hFq x₀ ι C' hC' with ⟨C₀, hC₀sz, hC₀comp⟩
    suffices 6 ≤ C₀.mcSize by omega
    have hnt : w 1 = 1 ∨ w 2 = 1 ∨ w 4 = 1 ∨ w 5 = 1 ∨ w 6 = 1 := by
      by_contra hall; push Not at hall
      have h1 : w 1 = 0 := (zmod2_eq_zero_or_one (w 1)).resolve_right hall.1
      have h2 : w 2 = 0 := (zmod2_eq_zero_or_one (w 2)).resolve_right hall.2.1
      have h4 : w 4 = 0 := (zmod2_eq_zero_or_one (w 4)).resolve_right hall.2.2.1
      have h5 : w 5 = 0 := (zmod2_eq_zero_or_one (w 5)).resolve_right hall.2.2.2.1
      have h6 : w 6 = 0 := (zmod2_eq_zero_or_one (w 6)).resolve_right hall.2.2.2.2
      apply hnot
      have heq : w = w 0 • Pi.single 0 1 + w 3 • Pi.single 3 1 := by
        ext i; fin_cases i <;> simp [h1, h2, h4, h5, h6]
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rcases zmod2_eq_zero_or_one (w 6) with hw6 | hw6
    · -- Case 1: w 6 = 0 → lift w to Vec 8 with zero (a₃, b₃)-part → `mc_trunc4_a3_inter_non_a3_ge_6`!
      let w₂ : Vec 8 := ![w 0, w 1, w 2, 0, w 3, w 4, w 5, 0]
      have ha3 : repA3 r 3 = 1 ∨ repA3 r 7 = 1 := Or.inl (by fin_cases r <;> rfl)
      have hna3 : w₂ 3 = 0 ∧ w₂ 7 = 0 := by simp [w₂]
      have hnt₂ : w₂ 1 = 1 ∨ w₂ 2 = 1 ∨ w₂ 5 = 1 ∨ w₂ 6 = 1 := by
        rcases hnt with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · rw [hw6] at h; exact absurd h (by decide)
      refine mc_trunc4_a3_inter_non_a3_ge_6 (repA3 r) w₂ ha3 hna3 hnt₂ ((embedA3 r).comp ι)
        ((embedA3_inj r).comp hinj)
        (fun y => embedA3_orth r (ι y))
        (fun y => ?_) C₀ hC₀comp
      have hdot : dotProduct w₂ (embedA3 r (ι y)) = dotProduct w (ι y) := by
        fin_cases r <;>
          simp only [w₂, embedA3, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_seven,
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            hw6, zero_mul, add_zero]
      dsimp only [LinearMap.comp_apply]; rw [hdot, horth y]
    · -- Case 2: w 6 = 1 → b₃ = k ⬝ᵥ x → `mc_trunc4_a3_inter_k6_ge_6`!
      let k : Vec 6 := ![w 0, w 1, w 2, w 3, w 4, w 5]
      let ι_k : Vec 6 →ₗ[ZMod 2] Vec 7 :=
        { toFun := fun x => ![x 0, x 1, x 2, x 3, x 4, x 5, dotProduct k x]
          map_add' := fun x₁ x₂ => by ext i; fin_cases i <;> simp [dotProduct_add]
          map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
      have hinj_k : Function.Injective ι_k := by
        intro x₁ x₂ h; ext i; fin_cases i
        · exact congr_fun h 0
        · exact congr_fun h 1
        · exact congr_fun h 2
        · exact congr_fun h 3
        · exact congr_fun h 4
        · exact congr_fun h 5
      have horth_k : ∀ x : Vec 6, dotProduct w (ι_k x) = 0 := by
        intro x
        have h2 : (2 : ZMod 2) = 0 := rfl
        simp only [ι_k, k, dotProduct, Fin.sum_univ_seven, Fin.sum_univ_six, LinearMap.coe_mk,
          AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw6, one_mul]
        ring_nf; simp [h2]
      have hrng : LinearMap.range ι_k = LinearMap.range ι :=
        range_eq_of_injective_orth hw ι_k ι hinj_k hinj horth_k horth
      rcases circuit_change_embedding ι ι_k (le_of_eq hrng) C₀ hC₀comp with ⟨C₁, hC₁sz, hC₁comp⟩
      have h6 := mc_trunc4_a3_inter_k6_ge_6 r k C₁ hC₁comp
      omega
  -- Also `6 ≤ C.mcSize` on all of Vec 7 (simply restrict to the hyperplane `v 6 = 0`!)
  have hfull : ∀ C₁ : MCCircuit 7 4, C₁.computes F → 6 ≤ C₁.mcSize := by
    intro C₁ hC₁
    let ι₀ : Vec 6 →ₗ[ZMod 2] Vec 7 :=
      { toFun := fun x => ![x 0, x 1, x 2, x 3, x 4, x 5, 0]
        map_add' := fun x₁ x₂ => by ext i; fin_cases i <;> simp
        map_smul' := fun c x => by ext i; fin_cases i <;> simp }
    have hC₁' : (C₁.compLinear ι₀).computes (fun j y => F j (0 + ι₀ y)) := by
      intro y j; simpa using C₁.compLinear_computes ι₀ hC₁ y j
    have hnot : (Pi.single 6 (1 : ZMod 2) : Vec 7) ∉
        Submodule.span (ZMod 2) ({Pi.single 0 1, Pi.single 3 1} : Set (Vec 7)) := by
      intro hmem
      rw [Submodule.mem_span_pair] at hmem
      rcases hmem with ⟨a, b, hab⟩
      have := congr_fun hab 6
      simp at this
    exact hH (Pi.single 6 1) (by intro h; exact absurd (congr_fun h 6) (by simp)) hnot 0 ι₀
      (fun x₁ x₂ h => by
        ext i; fin_cases i
        · exact congr_fun h 0
        · exact congr_fun h 1
        · exact congr_fun h 2
        · exact congr_fun h 3
        · exact congr_fun h 4
        · exact congr_fun h 5)
      (fun y => by simp [ι₀]) (C₁.compLinear ι₀) hC₁'
  exact circuit_collapse_outside_span2 (by omega) (Pi.single 0 1) (Pi.single 3 1) hfull hH C hC

/-! ## Track 13, Section 5: Exact Unrestricted `MC(TruncMul₄) = 8` and `MC(CycMul₄) = 8` -/


/-- Explicit involutive `𝔽₂`-linear coordinate change corresponding to `t = x + 1` between
`𝔽₂[t]/(t⁴)` and `𝔽₂[x]/(x⁴ + 1)` (involution on each 4-coordinate block). -/
def truncToCyc : Vec 8 →ₗ[ZMod 2] Vec 8 where
  toFun v :=
    ![v 0 + v 1 + v 2 + v 3, v 1 + v 3, v 2 + v 3, v 3,
      v 4 + v 5 + v 6 + v 7, v 5 + v 7, v 6 + v 7, v 7]
  map_add' v₁ v₂ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

lemma truncMul4_eq_cycMul4_comp (v : Vec 8) (j : Fin 4) :
    truncMul4 j v =
    ∑ i : Fin 4,
      (Matrix.of ![![1, 1, 1, 1], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]] :
        Matrix (Fin 4) (Fin 4) (ZMod 2)) j i * cycMul4 i (truncToCyc v) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h4 : (4 : ZMod 2) = 0 := rfl
  have h8 : (8 : ZMod 2) = 0 := rfl
  have h16 : (16 : ZMod 2) = 0 := rfl
  fin_cases j
  · simp [truncMul4, cycMul4, truncToCyc, Fin.sum_univ_four]
    ring_nf; simp only [h2, h4, h8, h16, mul_zero, add_zero]
  · simp [truncMul4, cycMul4, truncToCyc, Fin.sum_univ_four]
    ring_nf; simp only [h2, h4, h8, mul_zero, add_zero]
  · simp [truncMul4, cycMul4, truncToCyc, Fin.sum_univ_four]
    ring_nf; simp only [h2, h4, h8, mul_zero, add_zero]
  · simp [truncMul4, cycMul4, truncToCyc, Fin.sum_univ_four]
    ring_nf; simp only [h2, h4, mul_zero, add_zero]


namespace Internal

/-- **HEADLINE THEOREM 1 (`mc_truncMul4_ge_8`):**
Every unrestricted Boolean XOR–AND circuit (arbitrary depth, arbitrary nonlinear wire reuse)
computing polynomial multiplication in `𝔽₂[t]/(t⁴)` (`TruncMul₄`) requires at least **`8`** AND gates!
Combined with `mc_truncMul4_le_8`, this establishes **`MC(TruncMul₄) = qMC(TruncMul₄) = 8`**! -/
theorem mc_truncMul4_ge_8 (C : MCCircuit 8 4) (hC : C.computes truncMul4) : 8 ≤ C.mcSize := by
  -- Every non-trivial hyperplane w ∉ span{e₀, e₄} has MC ≥ 7 via `trunc4_orbit_normalize`!
  have hH : ∀ (w : Vec 8), w ≠ 0 →
      w ∉ Submodule.span (ZMod 2) ({Pi.single 0 1, Pi.single 4 1} : Set (Vec 8)) →
      ∀ (x₀ : Vec 8) (ι : Vec 7 →ₗ[ZMod 2] Vec 8),
        Function.Injective ι → (∀ y, dotProduct w (ι y) = 0) →
        ∀ C' : MCCircuit 7 4, C'.computes (fun j y => truncMul4 j (x₀ + ι y)) → 7 ≤ C'.mcSize := by
    intro w hw hnot x₀ ι hinj horth C' hC'
    rcases circuit_drop_shift_of_isQuad truncMul4_isQuad x₀ ι C' hC' with ⟨C₀, hC₀sz, hC₀comp⟩
    suffices 7 ≤ C₀.mcSize by omega
    have hnt : w 1 = 1 ∨ w 2 = 1 ∨ w 3 = 1 ∨ w 5 = 1 ∨ w 6 = 1 ∨ w 7 = 1 := by
      by_contra hall; push Not at hall
      have h1 : w 1 = 0 := (zmod2_eq_zero_or_one (w 1)).resolve_right hall.1
      have h2 : w 2 = 0 := (zmod2_eq_zero_or_one (w 2)).resolve_right hall.2.1
      have h3 : w 3 = 0 := (zmod2_eq_zero_or_one (w 3)).resolve_right hall.2.2.1
      have h5 : w 5 = 0 := (zmod2_eq_zero_or_one (w 5)).resolve_right hall.2.2.2.1
      have h6 : w 6 = 0 := (zmod2_eq_zero_or_one (w 6)).resolve_right hall.2.2.2.2.1
      have h7 : w 7 = 0 := (zmod2_eq_zero_or_one (w 7)).resolve_right hall.2.2.2.2.2
      apply hnot
      have heq : w = w 0 • Pi.single 0 1 + w 4 • Pi.single 4 1 := by
        ext i; fin_cases i <;> simp [h1, h2, h3, h5, h6, h7]
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rcases trunc4_orbit_normalize w hnt with ⟨Φ, hnorm⟩
    let w' := Φ.dual w
    let ι_norm : Vec 7 →ₗ[ZMod 2] Vec 8 := Φ.invLin.comp ι
    have hinj_norm : Function.Injective ι_norm := by
      intro y₁ y₂ h; apply hinj
      have := congr_arg Φ.toLin h; simpa [ι_norm, Φ.right_inv] using this
    have horth_norm : ∀ y, dotProduct w' (ι_norm y) = 0 := by
      intro y; rw [← Φ.dot_eq]; simpa [ι_norm, Φ.right_inv] using horth y
    have hC₁ : ∃ C₁ : MCCircuit 7 4, C₁.mcSize = C₀.mcSize ∧
        C₁.computes (fun j y => truncMul4 j (ι_norm y)) :=
      Φ.pullback ι_norm C₀ (fun y j => by simpa [ι_norm, Φ.right_inv] using hC₀comp y j)
    rcases hC₁ with ⟨C₁, hC₁sz, hC₁comp⟩
    have dispatch : ∀ (ι_rep : Vec 7 →ₗ[ZMod 2] Vec 8),
        Function.Injective ι_rep → (∀ y, dotProduct w' (ι_rep y) = 0) → w' ≠ 0 →
        (∀ C₂ : MCCircuit 7 4, C₂.computes (fun j y => truncMul4 j (ι_rep y)) → 7 ≤ C₂.mcSize) →
        7 ≤ C₀.mcSize := by
      intro ι_rep hinj_rep horth_rep hw'_ne hbound
      have hrng := range_eq_of_injective_orth hw'_ne ι_rep ι_norm hinj_rep hinj_norm horth_rep horth_norm
      rcases circuit_change_embedding ι_norm ι_rep (le_of_eq hrng) C₁ hC₁comp with ⟨C₂, hC₂sz, hC₂comp⟩
      have := hbound C₂ hC₂comp; omega
    rcases hnorm with ⟨β, hβ⟩ | h2t | ⟨opt, hopt⟩ | ⟨r, hr⟩
    · refine dispatch (embedA1Type1 β) (embedA1Type1_inj β)
        (fun y => by dsimp only [w']; rw [hβ]; simp [repA1Type1, embedA1Type1, dotProduct, Fin.sum_univ_eight, zmod2_add_self])
        (by dsimp only [w']; rw [hβ]; intro h; have := congr_fun h 1; simp [repA1Type1] at this)
        (mc_trunc4_a1_type1_ge_7 β)
    · refine dispatch embedA1Type2 embedA1Type2_inj
        (fun y => by dsimp only [w']; rw [h2t]; simp [repA1Type2, embedA1Type2, dotProduct, Fin.sum_univ_eight, zmod2_add_self])
        (by dsimp only [w']; rw [h2t]; intro h; exact absurd (congr_fun h 1) (by decide))
        mc_trunc4_a1_type2_ge_7
    · refine dispatch (embedA2 opt) (embedA2_inj opt)
        (fun y => by
          dsimp only [w']; rw [hopt]; fin_cases opt <;>
            simp [repA2, embedA2, a2L, dotProduct, Fin.sum_univ_eight, zmod2_add_self])
        (by dsimp only [w']; rw [hopt]; fin_cases opt <;> (intro h; exact absurd (congr_fun h 2) (by decide)))
        (mc_trunc4_a2_ge_7 opt)
    · refine dispatch (embedA3 r) (embedA3_inj r)
        (fun y => by dsimp only [w']; rw [hr]; exact embedA3_orth r y)
        (by dsimp only [w']; rw [hr]; fin_cases r <;> (intro h; exact absurd (congr_fun h 3) (by decide)))
        (mc_trunc4_a3_ge_7 r)
  -- `7 ≤ C.mcSize` on all of Vec 8 follows immediately by restricting to `embedA1Type1 0`!
  have hfull : ∀ C₁ : MCCircuit 8 4, C₁.computes truncMul4 → 7 ≤ C₁.mcSize := fun C₁ hC₁ =>
    mc_trunc4_a1_type1_ge_7 0 (C₁.compLinear (embedA1Type1 0)) (C₁.compLinear_computes (embedA1Type1 0) hC₁)
  exact circuit_collapse_outside_span2 (by omega) (Pi.single 0 1) (Pi.single 4 1) hfull hH C hC

/-- **Corollary (`not_qmc_truncMul4_7`):**
Exact depth-1 quadratic multiplicative complexity `qMC(TruncMul₄) = 8` (no 7-gate depth-1 circuit). -/
theorem not_qmc_truncMul4_7 : ¬ HasDepth1QMC truncMul4 7 := by
  rintro ⟨C, hsz, _, hcomp⟩
  have := mc_truncMul4_ge_8 C hcomp; omega


/-- **HEADLINE THEOREM 2 (`mc_cycMul4_ge_8`):**
Every unrestricted Boolean XOR–AND circuit (arbitrary depth, arbitrary nonlinear wire reuse)
computing cyclic convolution in `𝔽₂[x]/(x⁴ + 1)` (`CycMul₄`) requires at least **`8`** AND gates!
Combined with `mc_cycMul4_le_8`, this establishes **`MC(CycMul₄) = qMC(CycMul₄) = 8`**! -/
theorem mc_cycMul4_ge_8 (C : MCCircuit 8 4) (hC : C.computes cycMul4) : 8 ≤ C.mcSize := by
  let C₁ : MCCircuit 8 4 := C.compLinear truncToCyc
  have hC₁ : C₁.computes (fun j v => cycMul4 j (truncToCyc v)) := C.compLinear_computes truncToCyc hC
  let P : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    Matrix.of ![![1, 1, 1, 1], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]]
  rcases circuit_lin_outputs P C₁ hC₁ with ⟨C₂, hC₂sz, hC₂comp⟩
  have hC₂t : C₂.computes truncMul4 := fun v j => by
    rw [hC₂comp v j]; exact (truncMul4_eq_cycMul4_comp v j).symm
  have h8 := mc_truncMul4_ge_8 C₂ hC₂t
  have hsz1 : C₁.mcSize = C.mcSize := rfl
  omega

/-- **Corollary (`not_qmc_cycMul4_7`):**
Exact depth-1 quadratic multiplicative complexity `qMC(CycMul₄) = 8` (no 7-gate depth-1 circuit). -/
theorem not_qmc_cycMul4_7 : ¬ HasDepth1QMC cycMul4 7 := by
  rintro ⟨C, hsz, _, hcomp⟩
  have := mc_cycMul4_ge_8 C hcomp; omega


end Internal

end TruncMul4MC8
