# Track 58 • Stage 2 verification record

Branch `track58/neon-leapA2-boundary-gct-and-sparse-flags` starts from Stage 1 commit `11b707f7f132d7ab8fcc1cc9aa15951ee6ae1932` on `1392c12b47b542217e3b57023ae2472808d3c4af`. The umbrella is [`track58_master_capstone`](../../../RhoFloor/Frontier/Track58.lean#L13). It conjoins 197 theorem types and provides each original proof directly. The modules import only Mathlib and each other. No Track 55 module or root import change is required.

See [the brief](BRIEF.md) for domains and limitations and [the proof guide](PROOF_DRAFT.md) for the argument behind each declaration. In particular, the general continuous padding transfer assumes small-pencil closure membership. A separate proof for complex polynomial equations on restrictions to at most four variables removes that assumption. The reduction from irreducible representations is outside the formalization. The six-node result assumes the stated nodes or closure membership. The permanent Jacobian theorem is a lower bound. The row-space dimension and strict suffix theorems have explicit nondegeneracy conditions. T58.A1a/c, T58.A4, T58.B2a and the additional Stage 1 ranks, including `Jac₆ = 210/210` for the permanent pencil, are computational companions. **[OPEN WISH LEMMA] WL58-A1** and **[OPEN WISH LEMMA] WL58-A2** remain open.

## Reproduction

Run from `rhofloor/` in Bash. All compilation and checking uses core 3 with one Lean thread, 8 GiB of memory and zero swap. The Python checks use the standard library.

```bash
track58_scope() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 "$@"
}
track58_scope lake build RhoFloor.Frontier.Track58
modules=$(printf '%s\n' RhoFloor/Frontier/Track58*.lean | sed -e 's@/@.@g' -e 's@[.]lean$@@')
track58_scope lake env lean --run scripts/Axioms.lean $modules
dir=sketches/frontier_tracks/track58_leapA2_boundary_gct_and_sparse_flags
(cd "$dir" && taskset -c 3 python3 -W error -B verify_track58.py)
(cd "$dir" && taskset -c 3 python3 -W error -B probe_track58.py)
sha256sum "$dir"/{SKETCH.md,WISH_PROOFS.md,probe_track58.py}
```

The umbrella build completed successfully (18277 jobs). The package build emitted zero warnings. Both Python runs exited zero with warnings treated as errors. A Python AST check found 24 top-level verifier functions and zero unused functions. The independent verifier imports neither the Stage 1 probe nor Lean. It recomputes the matrix witnesses, checks perturbations and exercises both valid and degenerate cases. The timings printed by the separate Stage 1 probe vary.

### Independent verifier stdout

```text
A1b  block padding sizes 4..7; four-variable cubic tangent rank 20/20
A3a  exact moving smooth zeros and kernel directions, rank 2, nullity 1
A3b  Schur identity N=3..10 and positive even powers k=1..3
A3c  binary weights N=5..10; Vandermonde and quartic bounds 6, 7
A3d  row spaces of dimensions 4 and 6; zero first-row functional detected
A2a  Jac4 ranks over Q: permanent 65, determinant 64; 65x65 inverse mod 5; 6 singular points, independent quartics 6/70
A2b  skew ranks: det3 24, perm3 26; principal determinant 4; Pfaffian 2
B1a  middle wild gates 2, excess rank 1, output dimension 3; max bias 11/32
B1b  suffix lengths 0 and 2; largest cell 24/64; correlations 1, 3/4
B1c  unrestricted cancellation and exact S(2,3) bias 1/64; MC 3
B2b  all 256 three-bit functions; tight derivative dimensions 3 and 7
B3   k=1..4; exact states, absorption, strict growth; redundant mask control
Track 58 independent checks passed.
```

### Stage 1 SHA-256

```text
6298bcd94f955e174957add4cb9393bfa55816da59e6607af6876c80e3b9a5dc  SKETCH.md
0f6902db333e66ce969522c305c2c49eb09ee82276a944e9009048c300150760  WISH_PROOFS.md
6ed99999523ed6673d513360d8d340354aa4fdefabfb471cffa9044d293df59e  probe_track58.py
```

### Repository audit

```text
RhoFloor.Frontier.Track58: 1 decls checked, bad=0
RhoFloor.Frontier.Track58Bias: 78 decls checked, bad=0
RhoFloor.Frontier.Track58BorderCore: 44 decls checked, bad=0
RhoFloor.Frontier.Track58BoundaryCertsAndTeleportation: 44 decls checked, bad=0
RhoFloor.Frontier.Track58Fermat: 65 decls checked, bad=0
RhoFloor.Frontier.Track58GrassmannianBorderDC: 24 decls checked, bad=0
RhoFloor.Frontier.Track58HybridDegDAndUnrestrictedMC: 130 decls checked, bad=0
RhoFloor.Frontier.Track58JacData: 32 decls checked, bad=0
RhoFloor.Frontier.Track58Jacobian: 43 decls checked, bad=0
RhoFloor.Frontier.Track58Koszul: 61 decls checked, bad=0
RhoFloor.Frontier.Track58PaddingDominance: 35 decls checked, bad=0
RhoFloor.Frontier.Track58Pfaffian: 51 decls checked, bad=0
RhoFloor.Frontier.Track58RowScaling: 23 decls checked, bad=0
RhoFloor.Frontier.Track58SkewSquare: 18 decls checked, bad=0
TOTAL: 14 modules, 649 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Source inventory

The line counts include blank lines. The declaration counts include generated and private entries in each module. The public column counts non-private entries before name deduplication.

| Module | Lines | Declarations | Public |
| --- | ---: | ---: | ---: |
| [Track58](../../../RhoFloor/Frontier/Track58.lean) | 409 | 1 | 1 |
| [Track58Bias](../../../RhoFloor/Frontier/Track58Bias.lean) | 348 | 78 | 63 |
| [Track58BorderCore](../../../RhoFloor/Frontier/Track58BorderCore.lean) | 310 | 44 | 28 |
| [Track58BoundaryCertsAndTeleportation](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean) | 288 | 44 | 40 |
| [Track58Fermat](../../../RhoFloor/Frontier/Track58Fermat.lean) | 373 | 65 | 34 |
| [Track58GrassmannianBorderDC](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean) | 218 | 24 | 19 |
| [Track58HybridDegDAndUnrestrictedMC](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean) | 619 | 130 | 105 |
| [Track58JacData](../../../RhoFloor/Frontier/Track58JacData.lean) | 336 | 32 | 28 |
| [Track58Jacobian](../../../RhoFloor/Frontier/Track58Jacobian.lean) | 208 | 43 | 38 |
| [Track58Koszul](../../../RhoFloor/Frontier/Track58Koszul.lean) | 339 | 61 | 52 |
| [Track58PaddingDominance](../../../RhoFloor/Frontier/Track58PaddingDominance.lean) | 361 | 35 | 33 |
| [Track58Pfaffian](../../../RhoFloor/Frontier/Track58Pfaffian.lean) | 189 | 51 | 44 |
| [Track58RowScaling](../../../RhoFloor/Frontier/Track58RowScaling.lean) | 115 | 23 | 16 |
| [Track58SkewSquare](../../../RhoFloor/Frontier/Track58SkewSquare.lean) | 164 | 18 | 15 |
| **Total** | **4277** | **649** | **516** |

## Headline statements

The excerpts below reproduce the declaration headers from the source. Section variables, namespace openings and typeclass assumptions are inherited at the linked lines. Each excerpt ends before the proof assignment.

[`hybridDegD_wild_penalty_prefix_lb`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L190)

```lean
theorem hybridDegD_wild_penalty_prefix_lb (C : Circuit V) (O : Wires V)
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hA : 1 ≤ A) (hrank : finrank Bit O = r)
    (ho : O ≤ wires C.gates) (hg : Gap d A O)
    (hw : (wild d C.gates).length < r + wildExcessRank d C) :
    r + wildExcessRank d C + (A + 2^d - 1)/2^d - 1 ≤ C.mcSize
```

[`postDegD_indicator_witness`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L568)

```lean
theorem postDegD_indicator_witness {d : ℕ} (C : Circuit V) (h : ℕ)
    (hh : h ≤ C.mcSize) (base : IsDegDProgram d (C.gates.drop h)) (hd : 2 ≤ d)
    (f : BoolFn V) (hf : f ∈ RM V d) (ho : f ∈ wires C.gates) :
    ∃ g ∈ wires (C.gates.drop h), (1/2:ℚ)^h ≤ |corr (f+g)| ∧
      (1/2:ℚ)^(h*2^d) ≤ bias d (f+g)
```

[`postDegD_indicator_conditioning_lb`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L278)

```lean
theorem postDegD_indicator_conditioning_lb (C : Circuit V) (h : ℕ)
    (_hh : h ≤ C.mcSize) (_base : IsDegDProgram d (C.gates.drop h))
    (hd : 2 ≤ d) {f : BoolFn V} (hf : f ∈ RM V d) (ho : f ∈ wires C.gates)
    (hb : bias d f ≤ (1/2 : ℚ)^A) : (A+2^d-1)/2^d ≤ C.mcSize
```

[`postDegD_multi`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L288)

```lean
theorem postDegD_multi (C : Circuit V) (h : ℕ)
    (hh : h ≤ C.mcSize) (base : IsDegDProgram d (C.gates.drop h))
    (O : Wires V) (hd : 2 ≤ d) (hr : 1 ≤ r) (hA : 1 ≤ A) (hrank : finrank Bit O = r)
    (ho : O ≤ wires C.gates) (hg : Gap d A O) :
    max (r + wildExcessRank d C) ((A+2^d-1)/2^d) ≤ C.mcSize
```

[`unrestricted_bias`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L251)

```lean
theorem unrestricted_bias (C : Circuit V) (hd : 2 ≤ d) {f : BoolFn V}
    (hf : f ∈ RM V d) (ho : f ∈ wires C.gates) :
    (1/2 : ℚ)^(d*C.mcSize) ≤ bias d f
```

[`unrestricted_mc_ge_arank_div_d`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L271)

```lean
theorem unrestricted_mc_ge_arank_div_d (C : Circuit V) (hd : 2 ≤ d) {f : BoolFn V}
    (hf : f ∈ RM V d) (ho : f ∈ wires C.gates) (hb : bias d f ≤ (1/2 : ℚ)^A) :
    (A+d-1)/d ≤ C.mcSize
```

[`S₂_exact_mc`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L353)

```lean
theorem S₂_exact_mc (k : ℕ) :
    IsLeast {m | ∃ C : Circuit (Pairs k), C.mcSize = m ∧ S₂ k ∈ wires C.gates} k
```

[`xorConvolution_sq_eq_weight_smul_one`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L384)

```lean
theorem xorConvolution_sq_eq_weight_smul_one (f : BoolFn (Cube n)) :
    xorConvolution f * xorConvolution f = (weight f : Bit) • (1 : Matrix _ _ _)
```

[`xorConvolution_parity`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L477)

```lean
theorem xorConvolution_parity (f : BoolFn (Cube n)) :
    ((weight f : Bit) = 0 → finrank Bit (d₁ f) ≤ 2^(n-1)-1) ∧
    ((weight f : Bit) = 1 → finrank Bit (d₁ f) = 2^n-1)
```

[`reducible_padding_blockDiag_mem_detImage`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L288)

```lean
theorem reducible_padding_blockDiag_mem_detImage (k : ℕ) (l : X →ₗ[R] R)
    {f : X → R} (h : f ∈ detImage R X (Fin 3)) :
    (fun x => l x ^ k * f x) ∈ detImage R X (Fin k ⊕ Fin 3)
```

[`reducible_padding_closure`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L301)

```lean
theorem reducible_padding_closure [TopologicalSpace R] [ContinuousMul R]
    (k : ℕ) (l : X →ₗ[R] R) {f : X → R} (h : f ∈ closure (detImage R X (Fin 3))) :
    (fun x => l x ^ k * f x) ∈ closure (detImage R X (Fin k ⊕ Fin 3))
```

[`padding_wall`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L208)

```lean
theorem padding_wall {X : Type} [AddCommGroup X] [Module ℂ X]
    (k : ℕ) (l : X →ₗ[ℂ] ℂ) (S : Set (X → ℂ)) (hs : S ⊆ closure (detImage ℂ X (Fin 3)))
    (H : (X → ℂ) → ℂ) (hc : Continuous H)
    (hH : ∀ g ∈ detImage ℂ X (Fin k ⊕ Fin 3), H g = 0) :
    ∀ f ∈ S, H (fun x => l x^k * f x) = 0
```

[`quaternary_cubic_local`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L271)

```lean
theorem quaternary_cubic_local (g : Four → ℂ) (hg : g ∈ cubics4) :
    ∀ᶠ t : ℂ in 𝓝 0, (fun x => (vary 0 x).det + t*g x) ∈ detImage ℂ Four (Fin 3)
```

[`four_variable_padding_wall`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L287)

```lean
theorem four_variable_padding_wall (k : ℕ) (l : Four →ₗ[ℂ] ℂ)
    (H : (Four → ℂ) → ℂ)
    (ha : ∀ a b : Four → ℂ, Differentiable ℂ (fun t : ℂ => H (a + t • b)))
    (hz : ∀ f ∈ detImage ℂ Four (Fin k ⊕ Fin 3), H f = 0)
    (f : Four → ℂ) (hf : f ∈ cubics4) : H (fun x => l x^k * f x) = 0
```

[`small_pencil_padding_equation`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L332)

```lean
theorem small_pencil_padding_equation {X : Type} [AddCommGroup X] [Module ℂ X]
    (π : Four →ₗ[ℂ] X) (hs : Function.Surjective π) (k : ℕ) (l : X →ₗ[ℂ] ℂ)
    (Q : MvPolynomial X ℂ)
    (hz : ∀ f ∈ detImage ℂ X (Fin k ⊕ Fin 3), MvPolynomial.eval f Q = 0)
    (f : X → ℂ) (hf : f ∘ π ∈ cubics4) :
    MvPolynomial.eval (fun x => l x^k * f x) Q = 0
```

[`perm3_padding_equation_le_four`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L349)

```lean
theorem perm3_padding_equation_le_four {m : ℕ} (hm : m ≤ 4)
    (k : ℕ) (l : (Fin m → ℂ) →ₗ[ℂ] ℂ) (L : (Fin m → ℂ) →ₗ[ℂ] Mat₃ ℂ)
    (Q : MvPolynomial (Fin m → ℂ) ℂ)
    (hz : ∀ f ∈ detImage ℂ (Fin m → ℂ) (Fin k ⊕ Fin 3), MvPolynomial.eval f Q = 0) :
    MvPolynomial.eval (fun x => l x^k * perm₃ (L x)) Q = 0
```

[`padded_slice`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L21)

```lean
theorem padded_slice (f : (ι → K) → K) (k : ℕ) (c : Coeff K ι s)
    (h : c ∈ closure (paddedImage K ι s))
    (he : ∀ x, homValue c x = x none ^ k * f (fun i => x (some i))) : BorderRep f s
```

[`grassmannian_linearSubspace_border_dc_lb`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L182)

```lean
theorem grassmannian_linearSubspace_border_dc_lb {f : (ι → K) → K} {p : ι → K}
    (hf : Continuous f) (hom : ∀ (t : K) x, f (t • x) = t^d * f x) (hp : SmoothZero f p) :
    ((Fintype.card ι - alphaLin K f p : ℕ) : ℕ∞) ≤ borderDC K f
```

[`real_lorentz_border_dc_ge_pred_N`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L204)

```lean
theorem real_lorentz_border_dc_ge_pred_N (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ((n+1-1 : ℕ) : ℕ∞) ≤ borderDC ℝ (lorentz (n := n) k)
```

[`schur_complement_real_lorentz_ub`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L253)

```lean
theorem schur_complement_real_lorentz_ub (hn : 1 ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    (schur t x).det = t^(n-1) * (t^2 - ∑ i, x i^2)
```

[`real_lorentz_dc_ub`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L63)

```lean
theorem real_lorentz_dc_ub (n : ℕ) :
    dc ℝ (lorentz (n := n+1) 1) ≤ ((n+2 : ℕ) : ℕ∞)
```

[`complex_fermat_linearSubspace_cap`](../../../RhoFloor/Frontier/Track58Fermat.lean#L314)

```lean
theorem complex_fermat_linearSubspace_cap (hn : 1 ≤ n) (hd : 3 ≤ d)
    (p : Ix n → ℂ) (hp : ∀ i, p i^d = binaryWeight n i)
    (W : Space (Ix n)) (hw : p ∈ W) (hz : ∀ x ∈ W, fermat d x = 0) :
    let m := finrank ℂ W
    (2 ≤ m → 2*m + 1 ≤ n+1) ∧ (3 ≤ m → 2*m+2 ≤ n+1) ∧
    (4 ≤ d → (2 ≤ m → 2*m+2 ≤ n+1) ∧ (3 ≤ m → 2*m+4 ≤ n+1))
```

[`complex_fermat_border_dc_lbs`](../../../RhoFloor/Frontier/Track58Fermat.lean#L346)

```lean
theorem complex_fermat_border_dc_lbs (hd : 3 ≤ d)
    (hn : 6 ≤ n+1 ∨ (4 ≤ d ∧ 5 ≤ n+1)) :
    (((n+1+3)/2 : ℕ) : ℕ∞) ≤ borderDC ℂ (fermat (ι := Ix n) d) ∧
    (4 ≤ d → (n+1 = 8 → 6 ≤ borderDC ℂ (fermat (ι := Ix n) d)) ∧
      (n+1 = 10 → 7 ≤ borderDC ℂ (fermat (ι := Ix n) d)))
```

[`perm_rowScaling`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L29)

```lean
theorem perm_rowScaling (A : Table R n) (h : perm A = 0) :
    A ∈ (rowScaling A).range ∧ ∀ B ∈ (rowScaling A).range, perm B = 0
```

[`perm_rowScaling_subspace`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L93)

```lean
theorem perm_rowScaling_subspace {K : Type} [Field K] (hn : 1 ≤ n) (A : Table K n)
    (hz : perm A = 0) (hrows : ∀ i, A (some i) ≠ 0) :
    ∃ U ≤ (rowScaling A).range, A ∈ U ∧ (∀ B ∈ U, perm B = 0) ∧
      finrank K U = 2*(n+1)-2
```

[`perm_rowScaling_linearSubspace_dim`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L46)

```lean
theorem perm_rowScaling_linearSubspace_dim {K : Type} [Field K] (A : Table K n)
    (hz : perm A = 0) (hrows : ∀ i, A (some i) ≠ 0) (hfirst : firstRow A ≠ 0) :
    A ∈ (rowScaling A).range ∧ (∀ B ∈ (rowScaling A).range, perm B = 0) ∧
    finrank K (rowScaling A).range = 2*(n+1)-2
```

[`perm_rowScaling_free_rank`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L189)

```lean
theorem perm_rowScaling_free_rank (A : Table R n) (hz : perm A = 0)
    (hp : IsUnit (firstRow A (pivot n R)))
    (hr : ∀ i : Fin n, Function.Injective (fun a : R => a • A (some i))) :
    A ∈ (rowScaling A).range ∧ (∀ B ∈ (rowScaling A).range, perm B = 0) ∧
    finrank R (rowScaling A).range = 2*(n+1)-2
```

[`det3_six_independent_nodes_jac4_rank_le_64`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L155)

```lean
theorem det3_six_independent_nodes_jac4_rank_le_64 (f : Five K → K)
    (hc : CubicGradient f) (p : Fin 6 → Five K)
    (hn : ∀ i, f (p i) = 0 ∧ ∀ k, polar₂ f k (p i) = 0)
    (hi : Function.Surjective (evaluate₆ p)) : finrank K (Jac₄ f) ≤ 64
```

[`no_three_quartic_evaluations`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L180)

```lean
theorem no_three_quartic_evaluations (p : Fin 6 → Five K) (h : NoThree p) :
    Function.Surjective (evaluate₆ p)
```

[`jac4_rank_lower_semicontinuous`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L242)

```lean
theorem jac4_rank_lower_semicontinuous {F : Type} [RCLike F] (r : ℕ) :
    IsClosed {f : Five F → F | finrank F (Jac₄ f) ≤ r}
```

[`jac4_six_nodes_closure`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L260)

```lean
theorem jac4_six_nodes_closure {F : Type} [RCLike F] {f : Five F → F}
    (h : f ∈ closure {g | g ∈ linearForms F ^ 3 ∧ ∃ p : Fin 6 → Five F,
        (∀ i j k, i ≠ j → i ≠ k → p i ∉ span F {p j,p k}) ∧
        ∀ i, g (p i) = 0 ∧ ∀ k, polar₂ g k (p i) = 0}) :
    finrank F (Jac₄ f) ≤ 64
```

[`perm3_C5_jac4_rank_65_cert`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L87)

```lean
theorem perm3_C5_jac4_rank_65_cert : 65 ≤ finrank ℚ (Jac₄ (C₅ (R := ℚ)))
```

[`symK1_det3_rank_le_24`](../../../RhoFloor/Frontier/Track58Koszul.lean#L302)

```lean
theorem symK1_det3_rank_le_24 (L : Mat₃ F →ₗ[F] Mat₃ F) (P : Triple F) :
    (symK1 (fun x => (L x).det) P).rank ≤ 24
```

[`symK1_det3_closure`](../../../RhoFloor/Frontier/Track58Koszul.lean#L313)

```lean
theorem symK1_det3_closure (P : Triple F) {f : Mat₃ F → F} (hf : f ∈ closure (detOrbit F)) :
    (symK1 f P).rank ≤ 24
```

[`symK1_perm3_pfaffian26_deg13_cert`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L171)

```lean
theorem symK1_perm3_pfaffian26_deg13_cert :
    (principal perm₃ (P_wit R)).det = (2:R)^2
```

[`symK1_perm3_nonzero`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L176)

```lean
theorem symK1_perm3_nonzero {K : Type} [Field K] (h : (2:K) ≠ 0) :
    (principal perm₃ (P_wit K)).det ≠ 0
```

[`degree13_pfaffian_separator`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L142)

```lean
theorem degree13_pfaffian_separator :
    ∃ Q : CubicEquations, Q.totalDegree = 13 ∧ Q^2 = universalMinor.det ∧
      (∀ f ∈ closure (detOrbit ℂ), MvPolynomial.eval f Q = 0) ∧
      (MvPolynomial.eval perm₃ Q = 2 ∨ MvPolynomial.eval perm₃ Q = -2)
```

[`kStep_suffix_teleportation_inflation`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L50)

```lean
theorem kStep_suffix_teleportation_inflation (h : ZeroPairs f p q) :
    state f p 0 = f + ∑ i, delta (p i) ∧ state f p k = f ∧
    ∀ j : Fin k, let a := state f p j.val; let b := mask p q j; let z := state f p (j.val+1)
    z = a*b ∧ z*a = z ∧ z*b = z
```

[`absorbing_inputs_independent`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L78)

```lean
theorem absorbing_inputs_independent (h : ZeroPairs f p q) (hf : f ≠ 0)
    (j : Fin k) (a b c : Bit)
    (he : a • state f p j.val + b • mask p q j + c • (1 : BoolFn (Cube n)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0
```

[`suffix_nonredundant`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L100)

```lean
theorem suffix_nonredundant (h : ZeroPairs f p q) (U : Wires (Cube n))
    (hU : (1 : BoolFn (Cube n)) ∈ U) (hs : separates f p q U) (j : Fin k) :
    state f p (j.val+1) ∉ beforeStep f p q U j
```

[`two_zero_obstruction`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L274)

```lean
theorem two_zero_obstruction {n : ℕ} (a b : Cube n) (hab : a ≠ b) (U : Wires (Cube n)) :
    let p := fun _ : Fin 1 => a
    let q := fun _ : Fin 1 => b
    let f := mask p q 0
    ZeroPairs f p q ∧ state f p 1 ∈ beforeStep f p q U 0
```

## Complete public dependency audit

The repository checker above audited all 649 module entries including 133 private entries. Of the 516 non-private entries, `Matrix.col.eq_1` occurs in both `Track58HybridDegDAndUnrestrictedMC` and `Track58Koszul`. The 515 distinct public names below include generated projections, recursors, equation lemmas and auxiliary declarations. Each name was checked by `#print axioms` with the umbrella imported. The temporary print script produced 53 notices about explicitly naming generated auxiliary declarations. None affected the results.

To regenerate the names, set `tmp=$(mktemp -d)` and save the following snippet as `"$tmp/names.lean"`. Use the wrapper defined above.

```lean
import RhoFloor.Frontier.Track58
open Lean in
run_cmd do
  let env ← getEnv
  for modName in env.header.moduleNames do
    if modName.toString.startsWith "RhoFloor.Frontier.Track58" then
      let some idx := env.getModuleIdx? modName | throwError "Missing module"
      for n in env.header.moduleData[idx]!.constNames do
        if env.contains n then
          IO.println s!"{modName}\t{n}"
```

```bash
track58_scope lake env lean "$tmp/names.lean" > "$tmp/names"
{
  echo 'import RhoFloor.Frontier.Track58'
  cut -f2 "$tmp/names" | grep -v '^_private[.]' | sort -u | sed 's/^/#print axioms /'
} > "$tmp/show.lean"
track58_scope lake env lean "$tmp/show.lean"
```

Each row lists the exact dependency subset. `P` means `propext`, `C` means `Classical.choice`, `Q` means `Quot.sound` and `∅` means none. The distribution is 413 PCQ, 30 PQ, 31 P, 3 Q and 38 ∅.

| Fully qualified name | Module | Dependencies |
| --- | --- | --- |
| `Matrix.col.eq_1` | Track58HybridDegDAndUnrestrictedMC, Track58Koszul | Q |
| [`RhoFloor.Track58.Bit`](../../../RhoFloor/Frontier/Track58Bias.lean#L11) | Track58Bias | ∅ |
| [`RhoFloor.Track58.BoolFn`](../../../RhoFloor/Frontier/Track58Bias.lean#L12) | Track58Bias | ∅ |
| [`RhoFloor.Track58.BorderRep`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L72) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.Cell`](../../../RhoFloor/Frontier/Track58Koszul.lean#L77) | Track58Koszul | ∅ |
| [`RhoFloor.Track58.Cheap`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L60) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Cheap.eq_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.Circuit`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L24) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit._sizeOf_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit._sizeOf_inst` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.casesOn` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.ctorIdx` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.gates` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.legal` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.Circuit.mcSize`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L28) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.mcSize.eq_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.mk` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.mk._flat_ctor` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.mk.inj` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.mk.injEq` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.mk.noConfusion` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.mk.sizeOf_spec` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.noConfusion` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.noConfusionType` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.rec` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Circuit.recOn` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.Coeff`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L50) | Track58BorderCore | ∅ |
| [`RhoFloor.Track58.Cube`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L300) | Track58HybridDegDAndUnrestrictedMC | ∅ |
| [`RhoFloor.Track58.CubicEquations`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L90) | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.CubicGradient`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L140) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.C₅`](../../../RhoFloor/Frontier/Track58JacData.lean#L23) | Track58JacData | PQ |
| `RhoFloor.Track58.C₅.eq_1` | Track58Jacobian | PQ |
| [`RhoFloor.Track58.Euc`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L84) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.Five`](../../../RhoFloor/Frontier/Track58JacData.lean#L11) | Track58JacData | ∅ |
| [`RhoFloor.Track58.Four`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L56) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.Gap`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L57) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.Gate`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L12) | Track58HybridDegDAndUnrestrictedMC | ∅ |
| [`RhoFloor.Track58.IsDCleanGate`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L30) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.IsDegDProgram`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L33) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.Ix`](../../../RhoFloor/Frontier/Track58Fermat.lean#L155) | Track58Fermat | ∅ |
| [`RhoFloor.Track58.JacCert.cast_cubic`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L71) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.JacCert.cast_polar`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L74) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.JacCert.columns`](../../../RhoFloor/Frontier/Track58JacData.lean#L106) | Track58JacData | ∅ |
| [`RhoFloor.Track58.JacCert.digit`](../../../RhoFloor/Frontier/Track58JacData.lean#L305) | Track58JacData | P |
| [`RhoFloor.Track58.JacCert.dot`](../../../RhoFloor/Frontier/Track58JacData.lean#L314) | Track58JacData | P |
| `RhoFloor.Track58.JacCert.dot._f` | Track58JacData | P |
| `RhoFloor.Track58.JacCert.dot._sunfold` | Track58JacData | P |
| `RhoFloor.Track58.JacCert.dot._unsafe_rec` | Track58JacData | P |
| `RhoFloor.Track58.JacCert.dot.eq_1` | Track58Jacobian | P |
| `RhoFloor.Track58.JacCert.dot.eq_2` | Track58Jacobian | P |
| `RhoFloor.Track58.JacCert.dot.match_1` | Track58JacData | ∅ |
| [`RhoFloor.Track58.JacCert.dot_eq`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L31) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.JacCert.entry`](../../../RhoFloor/Frontier/Track58JacData.lean#L310) | Track58JacData | PQ |
| `RhoFloor.Track58.JacCert.entry.eq_1` | Track58Jacobian | PQ |
| [`RhoFloor.Track58.JacCert.entry_check`](../../../RhoFloor/Frontier/Track58JacData.lean#L326) | Track58JacData | PCQ |
| [`RhoFloor.Track58.JacCert.generator`](../../../RhoFloor/Frontier/Track58JacData.lean#L307) | Track58JacData | P |
| [`RhoFloor.Track58.JacCert.icols`](../../../RhoFloor/Frontier/Track58JacData.lean#L238) | Track58JacData | ∅ |
| [`RhoFloor.Track58.JacCert.inverse`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L38) | Track58Jacobian | PQ |
| `RhoFloor.Track58.JacCert.inverse.eq_1` | Track58Jacobian | PQ |
| [`RhoFloor.Track58.JacCert.inverse_check`](../../../RhoFloor/Frontier/Track58JacData.lean#L329) | Track58JacData | P |
| [`RhoFloor.Track58.JacCert.jrows`](../../../RhoFloor/Frontier/Track58JacData.lean#L172) | Track58JacData | ∅ |
| [`RhoFloor.Track58.JacCert.minor`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L36) | Track58Jacobian | PQ |
| `RhoFloor.Track58.JacCert.minor.eq_1` | Track58Jacobian | PQ |
| [`RhoFloor.Track58.JacCert.minor_mod`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L41) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.JacCert.minor_ne`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L63) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.JacCert.product`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L51) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.JacCert.sample`](../../../RhoFloor/Frontier/Track58JacData.lean#L306) | Track58JacData | P |
| [`RhoFloor.Track58.JacCert.samples`](../../../RhoFloor/Frontier/Track58JacData.lean#L40) | Track58JacData | ∅ |
| [`RhoFloor.Track58.JacCert.verify`](../../../RhoFloor/Frontier/Track58JacData.lean#L318) | Track58JacData | ∅ |
| `RhoFloor.Track58.JacCert.verify.eq_1` | Track58JacData | ∅ |
| [`RhoFloor.Track58.JacCert.verify_spec`](../../../RhoFloor/Frontier/Track58JacData.lean#L321) | Track58JacData | PQ |
| [`RhoFloor.Track58.Jac₄`](../../../RhoFloor/Frontier/Track58JacData.lean#L34) | Track58JacData | PQ |
| `RhoFloor.Track58.Jac₄.eq_1` | Track58BoundaryCertsAndTeleportation | PQ |
| [`RhoFloor.Track58.Legal`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L20) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Legal._f` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Legal._sunfold` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Legal._unsafe_rec` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Legal.eq_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.Legal.eq_2` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.L₅`](../../../RhoFloor/Frontier/Track58JacData.lean#L13) | Track58JacData | PQ |
| `RhoFloor.Track58.L₅._proof_1` | Track58JacData | P |
| `RhoFloor.Track58.L₅.eq_1` | Track58Jacobian | PQ |
| [`RhoFloor.Track58.Mat₃`](../../../RhoFloor/Frontier/Track58Koszul.lean#L76) | Track58Koszul | ∅ |
| [`RhoFloor.Track58.NoThree`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L176) | Track58Jacobian | PQ |
| [`RhoFloor.Track58.P_wit`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L13) | Track58Pfaffian | PQ |
| `RhoFloor.Track58.P_wit.eq_1` | Track58Pfaffian | PQ |
| [`RhoFloor.Track58.Pairs`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L301) | Track58HybridDegDAndUnrestrictedMC | ∅ |
| [`RhoFloor.Track58.Parameters`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L57) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.PfCert.Big`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L33) | Track58Pfaffian | ∅ |
| [`RhoFloor.Track58.PfCert.Idx`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L32) | Track58Pfaffian | ∅ |
| [`RhoFloor.Track58.PfCert.L`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L103) | Track58Pfaffian | PCQ |
| `RhoFloor.Track58.PfCert.L.eq_1` | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.PfCert.L_det`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L124) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.PfCert.M`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L91) | Track58Pfaffian | PQ |
| `RhoFloor.Track58.PfCert.M.eq_1` | Track58Pfaffian | PQ |
| [`RhoFloor.Track58.PfCert.U`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L90) | Track58Pfaffian | PQ |
| [`RhoFloor.Track58.PfCert.U_det`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L98) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.PfCert.U_tri`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L93) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.PfCert.columns`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L37) | Track58Pfaffian | ∅ |
| [`RhoFloor.Track58.PfCert.det_integer`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L135) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.PfCert.diagonal`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L118) | Track58Pfaffian | ∅ |
| [`RhoFloor.Track58.PfCert.elimination`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L120) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.PfCert.innerSum`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L105) | Track58Pfaffian | PCQ |
| `RhoFloor.Track58.PfCert.innerSum._f` | Track58Pfaffian | PCQ |
| `RhoFloor.Track58.PfCert.innerSum._sunfold` | Track58Pfaffian | PCQ |
| `RhoFloor.Track58.PfCert.innerSum._unsafe_rec` | Track58Pfaffian | PCQ |
| `RhoFloor.Track58.PfCert.innerSum.eq_1` | Track58Pfaffian | PCQ |
| `RhoFloor.Track58.PfCert.innerSum.eq_2` | Track58Pfaffian | PCQ |
| `RhoFloor.Track58.PfCert.innerSum.match_1` | Track58Pfaffian | ∅ |
| [`RhoFloor.Track58.PfCert.innerSum_eq`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L109) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.PfCert.order`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L35) | Track58Pfaffian | ∅ |
| [`RhoFloor.Track58.PfCert.permute`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L65) | Track58Pfaffian | P |
| `RhoFloor.Track58.PfCert.permute._proof_2` | Track58Pfaffian | P |
| `RhoFloor.Track58.PfCert.permute._proof_4` | Track58Pfaffian | P |
| `RhoFloor.Track58.PfCert.permute._proof_5` | Track58Pfaffian | P |
| [`RhoFloor.Track58.PfCert.swapPairs`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L71) | Track58Pfaffian | PCQ |
| `RhoFloor.Track58.PfCert.swapPairs.eq_1` | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.PfCert.swap_sign`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L86) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.PfCert.unorder`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L36) | Track58Pfaffian | ∅ |
| [`RhoFloor.Track58.Phi_d`](../../../RhoFloor/Frontier/Track58Bias.lean#L95) | Track58Bias | PCQ |
| `RhoFloor.Track58.Phi_d.eq_1` | Track58Bias | PCQ |
| [`RhoFloor.Track58.Phi_d_add`](../../../RhoFloor/Frontier/Track58Bias.lean#L97) | Track58Bias | PCQ |
| [`RhoFloor.Track58.Phi_multilinear`](../../../RhoFloor/Frontier/Track58Bias.lean#L112) | Track58Bias | PCQ |
| `RhoFloor.Track58.Phi_multilinear._proof_1` | Track58Bias | PCQ |
| `RhoFloor.Track58.Phi_multilinear._proof_2` | Track58Bias | PCQ |
| [`RhoFloor.Track58.Place`](../../../RhoFloor/Frontier/Track58Koszul.lean#L78) | Track58Koszul | ∅ |
| [`RhoFloor.Track58.RM`](../../../RhoFloor/Frontier/Track58Bias.lean#L75) | Track58Bias | PCQ |
| `RhoFloor.Track58.RM._proof_1` | Track58Bias | PCQ |
| `RhoFloor.Track58.RM._proof_2` | Track58Bias | PCQ |
| `RhoFloor.Track58.RM._proof_3` | Track58Bias | PCQ |
| [`RhoFloor.Track58.Rigid`](../../../RhoFloor/Frontier/Track58Fermat.lean#L84) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.Rows`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L13) | Track58RowScaling | ∅ |
| [`RhoFloor.Track58.SmoothZero`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L81) | Track58BorderCore | PCQ |
| `RhoFloor.Track58.SmoothZero._proof_1` | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.Space`](../../../RhoFloor/Frontier/Track58Fermat.lean#L12) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.SpaceTime`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L49) | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.Sq`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L65) | Track58BorderCore | ∅ |
| [`RhoFloor.Track58.S₂`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L303) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.S₂.eq_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.S₂_exact_mc`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L353) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.Table`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L14) | Track58RowScaling | ∅ |
| [`RhoFloor.Track58.Triple`](../../../RhoFloor/Frontier/Track58Koszul.lean#L202) | Track58Koszul | ∅ |
| [`RhoFloor.Track58.Wires`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L13) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.ZeroPairs`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L20) | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.ZeroPairs.casesOn` | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.ZeroPairs.inj` | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.ZeroPairs.inj'` | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.ZeroPairs.left` | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.ZeroPairs.mk` | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.ZeroPairs.mk._flat_ctor` | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.ZeroPairs.rec` | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.ZeroPairs.recOn` | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.ZeroPairs.right` | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.ZeroPairs.sep` | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.absorbing_inputs_independent`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L78) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.action`](../../../RhoFloor/Frontier/Track58Koszul.lean#L204) | Track58Koszul | PCQ |
| `RhoFloor.Track58.action._proof_4` | Track58Koszul | PCQ |
| `RhoFloor.Track58.action._proof_5` | Track58Koszul | PCQ |
| `RhoFloor.Track58.action.eq_1` | Track58Koszul | PCQ |
| [`RhoFloor.Track58.action_rank`](../../../RhoFloor/Frontier/Track58Koszul.lean#L217) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.adj`](../../../RhoFloor/Frontier/Track58Koszul.lean#L104) | Track58Koszul | PCQ |
| `RhoFloor.Track58.adj.eq_1` | Track58Koszul | PCQ |
| [`RhoFloor.Track58.adj_add`](../../../RhoFloor/Frontier/Track58Koszul.lean#L194) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.adj_one`](../../../RhoFloor/Frontier/Track58Koszul.lean#L128) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.adj_smul`](../../../RhoFloor/Frontier/Track58Koszul.lean#L198) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.adj_symm`](../../../RhoFloor/Frontier/Track58Koszul.lean#L108) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.affineSchur`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L51) | Track58GrassmannianBorderDC | PCQ |
| `RhoFloor.Track58.affineSchur._proof_1` | Track58GrassmannianBorderDC | P |
| `RhoFloor.Track58.affineSchur._proof_2` | Track58GrassmannianBorderDC | P |
| `RhoFloor.Track58.affineSchur.eq_1` | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.affine_bias`](../../../RhoFloor/Frontier/Track58Bias.lean#L313) | Track58Bias | PCQ |
| [`RhoFloor.Track58.affine_high`](../../../RhoFloor/Frontier/Track58Bias.lean#L296) | Track58Bias | PCQ |
| [`RhoFloor.Track58.affine_low`](../../../RhoFloor/Frontier/Track58Bias.lean#L309) | Track58Bias | PCQ |
| [`RhoFloor.Track58.affine_schur_det`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L56) | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.alphaLin`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L78) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.avg`](../../../RhoFloor/Frontier/Track58Bias.lean#L23) | Track58Bias | PCQ |
| `RhoFloor.Track58.avg.eq_1` | Track58Bias | PCQ |
| [`RhoFloor.Track58.avg_cons`](../../../RhoFloor/Frontier/Track58Bias.lean#L137) | Track58Bias | PCQ |
| [`RhoFloor.Track58.avg_const`](../../../RhoFloor/Frontier/Track58Bias.lean#L25) | Track58Bias | PCQ |
| [`RhoFloor.Track58.avg_mono`](../../../RhoFloor/Frontier/Track58Bias.lean#L29) | Track58Bias | PCQ |
| [`RhoFloor.Track58.avg_mul`](../../../RhoFloor/Frontier/Track58Bias.lean#L37) | Track58Bias | PCQ |
| [`RhoFloor.Track58.avg_prod`](../../../RhoFloor/Frontier/Track58Bias.lean#L209) | Track58Bias | PCQ |
| [`RhoFloor.Track58.avg_sq`](../../../RhoFloor/Frontier/Track58Bias.lean#L40) | Track58Bias | PCQ |
| [`RhoFloor.Track58.avg_subspace`](../../../RhoFloor/Frontier/Track58Bias.lean#L245) | Track58Bias | PCQ |
| [`RhoFloor.Track58.avg_swap`](../../../RhoFloor/Frontier/Track58Bias.lean#L32) | Track58Bias | PCQ |
| [`RhoFloor.Track58.beforeStep`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L93) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.bias`](../../../RhoFloor/Frontier/Track58Bias.lean#L132) | Track58Bias | PCQ |
| `RhoFloor.Track58.bias.eq_1` | Track58Bias | PCQ |
| [`RhoFloor.Track58.bias_ge_subspace`](../../../RhoFloor/Frontier/Track58Bias.lean#L255) | Track58Bias | PCQ |
| [`RhoFloor.Track58.bias_nonneg`](../../../RhoFloor/Frontier/Track58Bias.lean#L233) | Track58Bias | PCQ |
| [`RhoFloor.Track58.bias_succ`](../../../RhoFloor/Frontier/Track58Bias.lean#L144) | Track58Bias | PCQ |
| [`RhoFloor.Track58.bias_zero`](../../../RhoFloor/Frontier/Track58Bias.lean#L238) | Track58Bias | PCQ |
| [`RhoFloor.Track58.binaryWeight`](../../../RhoFloor/Frontier/Track58Fermat.lean#L157) | Track58Fermat | PCQ |
| `RhoFloor.Track58.binaryWeight._proof_1` | Track58Fermat | P |
| `RhoFloor.Track58.binaryWeight.eq_1` | Track58Fermat | PCQ |
| `RhoFloor.Track58.binaryWeight.eq_2` | Track58Fermat | PCQ |
| `RhoFloor.Track58.binaryWeight.match_1` | Track58Fermat | ∅ |
| [`RhoFloor.Track58.binaryWeight_ne`](../../../RhoFloor/Frontier/Track58Fermat.lean#L169) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.binaryWeight_sum`](../../../RhoFloor/Frontier/Track58Fermat.lean#L161) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.binary_rigid`](../../../RhoFloor/Frontier/Track58Fermat.lean#L227) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.bit_cases`](../../../RhoFloor/Frontier/Track58Bias.lean#L14) | Track58Bias | PCQ |
| [`RhoFloor.Track58.borderDC`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L75) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.budget`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L138) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.build_parallel`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L342) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.char_avg`](../../../RhoFloor/Frontier/Track58Bias.lean#L183) | Track58Bias | PCQ |
| [`RhoFloor.Track58.char_pos_mul`](../../../RhoFloor/Frontier/Track58Bias.lean#L196) | Track58Bias | PCQ |
| [`RhoFloor.Track58.cheap_span`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L106) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.cofactorFour`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L65) | Track58PaddingDominance | PCQ |
| `RhoFloor.Track58.cofactorFour.eq_1` | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.cofactor_tangent`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L94) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.commutation`](../../../RhoFloor/Frontier/Track58Koszul.lean#L136) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.commutator_kernel`](../../../RhoFloor/Frontier/Track58Koszul.lean#L152) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.compact_frame`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L122) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.complex_fermat_border_dc_lbs`](../../../RhoFloor/Frontier/Track58Fermat.lean#L346) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.complex_fermat_linearSubspace_cap`](../../../RhoFloor/Frontier/Track58Fermat.lean#L314) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.corr`](../../../RhoFloor/Frontier/Track58Bias.lean#L134) | Track58Bias | PCQ |
| `RhoFloor.Track58.corr.eq_1` | Track58Bias | PCQ |
| [`RhoFloor.Track58.corr_gate`](../../../RhoFloor/Frontier/Track58Bias.lean#L317) | Track58Bias | PCQ |
| [`RhoFloor.Track58.correct_all`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L78) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.corrected_gate_bias`](../../../RhoFloor/Frontier/Track58Bias.lean#L337) | Track58Bias | PCQ |
| [`RhoFloor.Track58.correction`](../../../RhoFloor/Frontier/Track58Koszul.lean#L122) | Track58Koszul | PCQ |
| `RhoFloor.Track58.correction.eq_1` | Track58Koszul | PCQ |
| [`RhoFloor.Track58.correction_trace`](../../../RhoFloor/Frontier/Track58Koszul.lean#L124) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.cube`](../../../RhoFloor/Frontier/Track58Bias.lean#L58) | Track58Bias | PCQ |
| `RhoFloor.Track58.cube._f` | Track58Bias | PCQ |
| `RhoFloor.Track58.cube._proof_1` | Track58Bias | PCQ |
| `RhoFloor.Track58.cube._proof_2` | Track58Bias | P |
| `RhoFloor.Track58.cube._sunfold` | Track58Bias | PCQ |
| `RhoFloor.Track58.cube._unsafe_rec` | Track58Bias | PCQ |
| `RhoFloor.Track58.cube.eq_1` | Track58Bias | PCQ |
| `RhoFloor.Track58.cube.eq_2` | Track58Bias | PCQ |
| `RhoFloor.Track58.cube.match_1` | Track58Bias | ∅ |
| [`RhoFloor.Track58.cube_cons`](../../../RhoFloor/Frontier/Track58Bias.lean#L62) | Track58Bias | PCQ |
| [`RhoFloor.Track58.cube_diff`](../../../RhoFloor/Frontier/Track58Bias.lean#L65) | Track58Bias | PCQ |
| [`RhoFloor.Track58.cube_restrict`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L210) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.cube_twice`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L382) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.cubicSample`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L85) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.cubicSample_smooth`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L87) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.cubic_tangent`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L140) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.cubics4`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L200) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.dc`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L45) | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.degree13_pfaffian_separator`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L142) | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.delta`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L14) | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.delta.eq_1` | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.derivative_dim`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L464) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.det3_six_independent_nodes_jac4_rank_le_64`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L155) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.detBlock`](../../../RhoFloor/Frontier/Track58Koszul.lean#L244) | Track58Koszul | PCQ |
| `RhoFloor.Track58.detBlock.eq_1` | Track58Koszul | PCQ |
| [`RhoFloor.Track58.detBlock_change`](../../../RhoFloor/Frontier/Track58Koszul.lean#L266) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.detBlock_cost`](../../../RhoFloor/Frontier/Track58Koszul.lean#L285) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.detBlock_unit_cost`](../../../RhoFloor/Frontier/Track58Koszul.lean#L273) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.detCoeffs`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L67) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.detImage`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L284) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.detOrbit`](../../../RhoFloor/Frontier/Track58Koszul.lean#L310) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.diagonal_hessian`](../../../RhoFloor/Frontier/Track58Fermat.lean#L231) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.diff`](../../../RhoFloor/Frontier/Track58Bias.lean#L50) | Track58Bias | PCQ |
| `RhoFloor.Track58.diff._proof_2` | Track58Bias | PCQ |
| `RhoFloor.Track58.diff._proof_3` | Track58Bias | PCQ |
| [`RhoFloor.Track58.diff_apply`](../../../RhoFloor/Frontier/Track58Bias.lean#L55) | Track58Bias | PCQ |
| [`RhoFloor.Track58.dim_mat`](../../../RhoFloor/Frontier/Track58Koszul.lean#L167) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.disjoint_cost`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L130) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.dual_mem_forms`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L144) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.d₁`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L415) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.d₁.eq_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.eliminate_gate`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L533) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.evaluate₆`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L135) | Track58Jacobian | PCQ |
| `RhoFloor.Track58.evaluate₆._proof_1` | Track58Jacobian | PCQ |
| `RhoFloor.Track58.evaluate₆._proof_2` | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.evaluationMatrix`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L227) | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.evaluationMatrix.eq_1` | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.evaluation_equation_entire`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L317) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.evaluation_rank`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L231) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.extra_kernel`](../../../RhoFloor/Frontier/Track58Koszul.lean#L171) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.fermat`](../../../RhoFloor/Frontier/Track58Fermat.lean#L14) | Track58Fermat | PCQ |
| `RhoFloor.Track58.fermat.eq_1` | Track58Fermat | PCQ |
| [`RhoFloor.Track58.fermat_point`](../../../RhoFloor/Frontier/Track58Fermat.lean#L296) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.finite_separation`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L207) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.firstRow`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L18) | Track58RowScaling | PCQ |
| `RhoFloor.Track58.firstRow._proof_1` | Track58RowScaling | PCQ |
| `RhoFloor.Track58.firstRow._proof_2` | Track58RowScaling | PCQ |
| `RhoFloor.Track58.firstRow.eq_1` | Track58RowScaling | PCQ |
| [`RhoFloor.Track58.four_variable_padding_wall`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L287) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.free_hyperplane`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L161) | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.freeze`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L216) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.gap_cost`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L145) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.generated`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L40) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.generated._f` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.generated._sunfold` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.generated._unsafe_rec` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.generated.eq_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.generated.eq_2` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.generated.match_1` | Track58HybridDegDAndUnrestrictedMC | ∅ |
| [`RhoFloor.Track58.generated_append`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L45) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.generated_cost`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L68) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.gowersSum_step_sq_le`](../../../RhoFloor/Frontier/Track58Bias.lean#L150) | Track58Bias | PCQ |
| [`RhoFloor.Track58.gowers_mono`](../../../RhoFloor/Frontier/Track58Bias.lean#L171) | Track58Bias | PCQ |
| [`RhoFloor.Track58.grassmannian_linearSubspace_border_dc_lb`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L182) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.grouped_quartic_bounds`](../../../RhoFloor/Frontier/Track58Fermat.lean#L277) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.homValue`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L16) | Track58GrassmannianBorderDC | PCQ |
| `RhoFloor.Track58.homValue.eq_1` | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.homogeneous_cubic_gradient`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L167) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.hybridDegD_wild_penalty_prefix_lb`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L190) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.image_basis`](../../../RhoFloor/Frontier/Track58Koszul.lean#L18) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.incidence_limit`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L135) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.initial`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L59) | Track58PaddingDominance | PCQ |
| `RhoFloor.Track58.initial._proof_1` | Track58PaddingDominance | P |
| `RhoFloor.Track58.initial.eq_1` | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.inverse_skew`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L19) | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.jac4_rank_lower_semicontinuous`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L242) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.jac4_six_nodes_closure`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L260) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.jacGenerator`](../../../RhoFloor/Frontier/Track58JacData.lean#L31) | Track58JacData | PQ |
| `RhoFloor.Track58.jacGenerator.eq_1` | Track58Jacobian | PQ |
| [`RhoFloor.Track58.jac_eval_le`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L17) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.jac_finite`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L13) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.jac_quartic`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L142) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.jacobian_closure_bound`](../../../RhoFloor/Frontier/Track58Koszul.lean#L323) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.jensen`](../../../RhoFloor/Frontier/Track58Bias.lean#L162) | Track58Bias | PCQ |
| [`RhoFloor.Track58.kStep_suffix_teleportation_inflation`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L50) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.kernel_eqs`](../../../RhoFloor/Frontier/Track58Koszul.lean#L210) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.last_add`](../../../RhoFloor/Frontier/Track58Bias.lean#L89) | Track58Bias | PCQ |
| [`RhoFloor.Track58.linearForms`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L108) | Track58Jacobian | PQ |
| `RhoFloor.Track58.linearForms.eq_1` | Track58Jacobian | PQ |
| [`RhoFloor.Track58.lorentz`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L201) | Track58BorderCore | PCQ |
| `RhoFloor.Track58.lorentz.eq_1` | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.mask`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L18) | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.mask.eq_1` | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.matrix_rank_closed`](../../../RhoFloor/Frontier/Track58Koszul.lean#L56) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.mon_finite`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L124) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.monomial3`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L198) | Track58PaddingDominance | PCQ |
| `RhoFloor.Track58.monomial3.eq_1` | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.mono₄`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L113) | Track58Jacobian | PQ |
| `RhoFloor.Track58.mono₄.eq_1` | Track58Jacobian | PQ |
| [`RhoFloor.Track58.multilin_tensorBias_mul_le_add`](../../../RhoFloor/Frontier/Track58Bias.lean#L214) | Track58Bias | PCQ |
| [`RhoFloor.Track58.no_three_of_not_in_plane`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L156) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.no_three_quartic_evaluations`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L180) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.normalized_cost`](../../../RhoFloor/Frontier/Track58Koszul.lean#L247) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.off_diagonal_rank_one_rigidity`](../../../RhoFloor/Frontier/Track58Fermat.lean#L110) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.onSpace`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L201) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.onSpace._proof_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.onSpace._proof_2` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.onSpace._proof_4` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.one_extra`](../../../RhoFloor/Frontier/Track58Fermat.lean#L101) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.ordered_products`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L114) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.outside`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L27) | Track58BoundaryCertsAndTeleportation | ∅ |
| [`RhoFloor.Track58.paddedImage`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L18) | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.padded_slice`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L21) | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.padding_wall`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L208) | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.pair_bias`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L317) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.pair_diff`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L305) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.pair_low`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L310) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.pencil_cubics4`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L235) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.pencil_frame`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L88) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.perm`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L16) | Track58RowScaling | PCQ |
| `RhoFloor.Track58.perm.eq_1` | Track58RowScaling | PCQ |
| [`RhoFloor.Track58.perm3_C5_jac4_rank_65_cert`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L87) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.perm3_not_mem_det3_closure`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L181) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.perm3_padding_equation_le_four`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L349) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.perm3_restriction_padding_wall`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L310) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.perm_cast`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L146) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.perm_rowScaling`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L29) | Track58RowScaling | PCQ |
| [`RhoFloor.Track58.perm_rowScaling_free_rank`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L189) | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.perm_rowScaling_linearSubspace_dim`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L46) | Track58RowScaling | PCQ |
| [`RhoFloor.Track58.perm_rowScaling_subspace`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L93) | Track58RowScaling | PCQ |
| [`RhoFloor.Track58.perm₃`](../../../RhoFloor/Frontier/Track58JacData.lean#L18) | Track58JacData | P |
| `RhoFloor.Track58.perm₃._proof_1` | Track58JacData | P |
| `RhoFloor.Track58.perm₃.eq_1` | Track58Jacobian | P |
| [`RhoFloor.Track58.phase`](../../../RhoFloor/Frontier/Track58Bias.lean#L17) | Track58Bias | PCQ |
| `RhoFloor.Track58.phase.eq_1` | Track58Bias | PCQ |
| [`RhoFloor.Track58.phase_add`](../../../RhoFloor/Frontier/Track58Bias.lean#L19) | Track58Bias | PCQ |
| [`RhoFloor.Track58.pivot`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L156) | Track58GrassmannianBorderDC | ∅ |
| `RhoFloor.Track58.pivot.eq_1` | Track58GrassmannianBorderDC | ∅ |
| [`RhoFloor.Track58.pointed_subspace`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L66) | Track58RowScaling | PCQ |
| [`RhoFloor.Track58.polar_step`](../../../RhoFloor/Frontier/Track58Fermat.lean#L44) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.polar₂`](../../../RhoFloor/Frontier/Track58JacData.lean#L26) | Track58JacData | P |
| `RhoFloor.Track58.polar₂._proof_1` | Track58JacData | P |
| `RhoFloor.Track58.polar₂.eq_1` | Track58Koszul | P |
| [`RhoFloor.Track58.positive_binary_sum`](../../../RhoFloor/Frontier/Track58Fermat.lean#L164) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.postDegD_indicator_conditioning_lb`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L278) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.postDegD_indicator_witness`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L568) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.postDegD_multi`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L288) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.principal`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L20) | Track58Pfaffian | PQ |
| [`RhoFloor.Track58.principal_cast`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L156) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.principal_vanishes`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L23) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.probe`](../../../RhoFloor/Frontier/Track58Koszul.lean#L239) | Track58Koszul | PCQ |
| `RhoFloor.Track58.probe._proof_1` | Track58Koszul | PCQ |
| `RhoFloor.Track58.probe._proof_2` | Track58Koszul | PCQ |
| `RhoFloor.Track58.probe.eq_1` | Track58Koszul | PCQ |
| [`RhoFloor.Track58.quartics`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L111) | Track58Jacobian | PCQ |
| `RhoFloor.Track58.quartics.eq_1` | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.quartics_cap`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L130) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.quartics_finite`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L127) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.quartics_span`](../../../RhoFloor/Frontier/Track58Jacobian.lean#L115) | Track58Jacobian | PCQ |
| [`RhoFloor.Track58.quaternary_cubic_local`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L271) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.real_lorentz_border_dc_ge_pred_N`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L204) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.real_lorentz_dc_ub`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L63) | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.reducible_padding_blockDiag_mem_detImage`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L288) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.reducible_padding_closure`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L301) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.rigid_grows`](../../../RhoFloor/Frontier/Track58Fermat.lean#L88) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.rm_succ`](../../../RhoFloor/Frontier/Track58Bias.lean#L83) | Track58Bias | PCQ |
| [`RhoFloor.Track58.root_lift`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L17) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.rowScaling`](../../../RhoFloor/Frontier/Track58RowScaling.lean#L23) | Track58RowScaling | PCQ |
| `RhoFloor.Track58.rowScaling._proof_1` | Track58RowScaling | PCQ |
| `RhoFloor.Track58.rowScaling._proof_2` | Track58RowScaling | PCQ |
| `RhoFloor.Track58.rowScaling.eq_1` | Track58RowScaling | PCQ |
| [`RhoFloor.Track58.sampleMap`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L202) | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.sampleMap._proof_1` | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.sampleMap._proof_2` | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.sample_cubic_tangent`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L202) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.schur`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L250) | Track58BorderCore | PCQ |
| `RhoFloor.Track58.schur.eq_1` | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.schur_complement_real_lorentz_ub`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L253) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.selector_gap`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L598) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.separates`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L97) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.shift_not_derivative`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L436) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.shift_range`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L417) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.skewBlock`](../../../RhoFloor/Frontier/Track58Koszul.lean#L87) | Track58Koszul | PQ |
| `RhoFloor.Track58.skewBlock._proof_1` | Track58Koszul | P |
| `RhoFloor.Track58.skewBlock.eq_1` | Track58Koszul | PQ |
| [`RhoFloor.Track58.skew_rank_even`](../../../RhoFloor/Frontier/Track58Koszul.lean#L31) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.skew_scalar`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L15) | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.skew_square_field`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L27) | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.skew_square_ring`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L72) | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.skipFirst`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L16) | Track58Pfaffian | P |
| `RhoFloor.Track58.skipFirst._proof_1` | Track58Pfaffian | P |
| [`RhoFloor.Track58.small_pencil_padding_equation`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L332) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.split_gate_fourier`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L521) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.state`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L16) | Track58BoundaryCertsAndTeleportation | PCQ |
| `RhoFloor.Track58.state.eq_1` | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.state_off`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L44) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.state_p`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L29) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.state_q`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L37) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.subset_sum_free`](../../../RhoFloor/Frontier/Track58Fermat.lean#L174) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.suffix_correlation`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L546) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.suffix_nonredundant`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L100) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.sum_dim`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L63) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.sum_weight`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L376) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.support_degree_lower_bound`](../../../RhoFloor/Frontier/Track58GrassmannianBorderDC.lean#L107) | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.symK1`](../../../RhoFloor/Frontier/Track58Koszul.lean#L93) | Track58Koszul | PQ |
| `RhoFloor.Track58.symK1.eq_1` | Track58Koszul | PQ |
| [`RhoFloor.Track58.symK1_det3_closure`](../../../RhoFloor/Frontier/Track58Koszul.lean#L313) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.symK1_det3_rank_le_24`](../../../RhoFloor/Frontier/Track58Koszul.lean#L302) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.symK1_perm3_nonzero`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L176) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.symK1_perm3_pfaffian26_deg13_cert`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L171) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.symK1_skew`](../../../RhoFloor/Frontier/Track58Koszul.lean#L96) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.tangent_line_image`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L13) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.three_square_proportional`](../../../RhoFloor/Frontier/Track58Fermat.lean#L258) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.three_square_vandermonde`](../../../RhoFloor/Frontier/Track58Fermat.lean#L250) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.through_origin`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L165) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.track58_master_capstone`](../../../RhoFloor/Frontier/Track58.lean#L13) | Track58 | PCQ |
| [`RhoFloor.Track58.tri`](../../../RhoFloor/Frontier/Track58Koszul.lean#L82) | Track58Koszul | ∅ |
| `RhoFloor.Track58.tri.eq_1` | Track58Koszul | ∅ |
| [`RhoFloor.Track58.triForm`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L92) | Track58SkewSquare | PCQ |
| `RhoFloor.Track58.triForm.eq_1` | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.tri_cast`](../../../RhoFloor/Frontier/Track58Pfaffian.lean#L150) | Track58Pfaffian | PCQ |
| [`RhoFloor.Track58.tri_det`](../../../RhoFloor/Frontier/Track58Koszul.lean#L113) | Track58Koszul | PCQ |
| [`RhoFloor.Track58.triple_mem_cubics4`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L212) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.twice`](../../../RhoFloor/Frontier/Track58Bias.lean#L15) | Track58Bias | PCQ |
| [`RhoFloor.Track58.two_zero_obstruction`](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L274) | Track58BoundaryCertsAndTeleportation | PCQ |
| [`RhoFloor.Track58.unLp`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L85) | Track58BorderCore | PCQ |
| `RhoFloor.Track58.unLp._proof_1` | Track58BorderCore | P |
| [`RhoFloor.Track58.unitCell`](../../../RhoFloor/Frontier/Track58Koszul.lean#L85) | Track58Koszul | Q |
| `RhoFloor.Track58.unitCell.eq_1` | Track58Pfaffian | Q |
| [`RhoFloor.Track58.unitParameter`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L72) | Track58PaddingDominance | PCQ |
| `RhoFloor.Track58.unitParameter.eq_1` | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.universalK`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L95) | Track58SkewSquare | PCQ |
| `RhoFloor.Track58.universalK.eq_1` | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.universalMinor`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L97) | Track58SkewSquare | PCQ |
| `RhoFloor.Track58.universalMinor.eq_1` | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.universal_degree`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L118) | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.universal_eval`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L109) | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.universal_skew`](../../../RhoFloor/Frontier/Track58SkewSquare.lean#L99) | Track58SkewSquare | PCQ |
| [`RhoFloor.Track58.unrestricted_bias`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L251) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.unrestricted_mc_ge_arank_div_d`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L271) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.valAt`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L53) | Track58BorderCore | PCQ |
| `RhoFloor.Track58.valAt.eq_1` | Track58GrassmannianBorderDC | PCQ |
| [`RhoFloor.Track58.valAt_smooth`](../../../RhoFloor/Frontier/Track58BorderCore.lean#L56) | Track58BorderCore | PCQ |
| [`RhoFloor.Track58.variedPencil`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L252) | Track58PaddingDominance | PCQ |
| `RhoFloor.Track58.variedPencil._proof_4` | Track58PaddingDominance | PCQ |
| `RhoFloor.Track58.variedPencil._proof_5` | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.vary`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L62) | Track58PaddingDominance | PCQ |
| `RhoFloor.Track58.vary.eq_1` | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.vary_one`](../../../RhoFloor/Frontier/Track58PaddingDominance.lean#L75) | Track58PaddingDominance | PCQ |
| [`RhoFloor.Track58.weight`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L374) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.weight._proof_1` | Track58HybridDegDAndUnrestrictedMC | P |
| `RhoFloor.Track58.weight.eq_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.weighted`](../../../RhoFloor/Frontier/Track58Fermat.lean#L16) | Track58Fermat | PCQ |
| `RhoFloor.Track58.weighted._proof_1` | Track58Fermat | PCQ |
| `RhoFloor.Track58.weighted._proof_2` | Track58Fermat | PCQ |
| `RhoFloor.Track58.weighted.eq_1` | Track58Fermat | PCQ |
| [`RhoFloor.Track58.weighted_dimension`](../../../RhoFloor/Frontier/Track58Fermat.lean#L21) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.weighted_lower`](../../../RhoFloor/Frontier/Track58Fermat.lean#L62) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.weighted_products`](../../../RhoFloor/Frontier/Track58Fermat.lean#L69) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.weighted_rigid`](../../../RhoFloor/Frontier/Track58Fermat.lean#L195) | Track58Fermat | PCQ |
| [`RhoFloor.Track58.wild`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L36) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wild._f` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wild._sunfold` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wild._unsafe_rec` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wild.eq_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wild.eq_2` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.wildExcessRank`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L53) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wildExcessRank._proof_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wildExcessRank._proof_2` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wildExcessRank._proof_3` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.wires`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L16) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wires._f` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wires._sunfold` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wires._unsafe_rec` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wires.eq_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wires.eq_2` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.wires.match_1` | Track58HybridDegDAndUnrestrictedMC | ∅ |
| [`RhoFloor.Track58.xorConvolution`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L371) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| `RhoFloor.Track58.xorConvolution.eq_1` | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.xorConvolution_parity`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L477) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.xorConvolution_sq_eq_weight_smul_one`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L384) | Track58HybridDegDAndUnrestrictedMC | PCQ |
| [`RhoFloor.Track58.xor_swap`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L408) | Track58HybridDegDAndUnrestrictedMC | PCQ |
