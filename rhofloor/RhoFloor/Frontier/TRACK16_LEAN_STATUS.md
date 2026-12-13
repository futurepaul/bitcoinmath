# Track 16 Lean 4 Formalization Status (`RhoFloor/Frontier/Track16.lean`)

**Verification Commands:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track16.lean
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean --stdin < RhoFloor/Frontier/Track16.lean
```
**Status:** **PASS — Exit code `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`.**
**Toolchain:** Lean `v4.36.0` / Mathlib4 `v4.36.0` (5,730 lines, single self-contained file [`RhoFloor/Frontier/Track16.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean), importing only `Mathlib` and prebuilt `RhoFloor.FixedGenWeilTransferFloor`, `~14s` check time).
**Axiom Footprint:** Every one of the **23 audited headline theorems/definitions** depends strictly on `[propext, Classical.choice, Quot.sound]` (verified via both direct file compilation and `lake env lean --stdin < RhoFloor/Frontier/Track16.lean`; verbatim output reproduced in Section 3 below).

**Research & Verification Companions:**
- [`sketches/frontier_tracks/track16_twisted_elliptic_stepanov/BRIEF.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track16_twisted_elliptic_stepanov/BRIEF.md)
- [`sketches/frontier_tracks/track16_twisted_elliptic_stepanov/PROOF_DRAFT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track16_twisted_elliptic_stepanov/PROOF_DRAFT.md)
- [`sketches/frontier_tracks/track16_twisted_elliptic_stepanov/verify_track16.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track16_twisted_elliptic_stepanov/verify_track16.py) (exit code `0`, `<2s`)

---

## 1. Honest Scope & Walls vs. Fences Disclosure

1. **First Twisted Elliptic Bombieri–Stepanov Character Sum (`Artin–Schreier on E`) — FENCE 2 COMPLETELY DISCHARGED (Front 1):**
   - **Unconditionally proved in Lean 4 (ZERO étale cohomology, ZERO `L`-series, standard axioms only):**
     - Constructed the concrete Artin–Schreier–elliptic coordinate ring `ArtinSchreierEllipticRing p F a b ξ η c := AdjoinRoot (X^p - X - C (ξ x + η y + c))` over `EllipticCoordRing F 1 a b` for **any** `p ≥ 5`, smooth `(a, b)`, `η ≠ 0`, and **arbitrary constant shift `c ∈ F`** (crucial for handling `p ∣ m` twists!).
     - Proved via mod-`p` residue separation (`gcd(3, p) = 1`) that `degInf` is strictly multiplicative (`degInf_mul`), making `ArtinSchreierEllipticRing` an integral domain (`isDomain_of_ne_zero`) and a genuine `BombieriCurveRing` (`toBombieriCurveRing`) with exact Weierstrass numerical semigroup `⟨3, 2p, 3p⟩`, exact genus **`g = 2p - 1`** (`asEllGaps_card_eq`, largest gap `4p - 3`), and exact Riemann–Roch dimension lower bound `finrank F (L m) ≥ m + 1 - (2p - 1)` (`asEll_finrank_ge`).
     - Constructed the exact Artin–Schreier Galois group action `galoisAut j : t ↦ t + j` (`j : ZMod p`), proved exact Galois norm descent `normToEll W ∈ EllipticCoordRing` (`embed (normToEll W) = ∏ j, galoisAut j W`) and total norm `normToX W ∈ F[X]` with exact degree `(normToX W).degree = degInf W` (`normToX_degree_eq`), and proved exact Bézout zero-counting `S.card * r ≤ degInf W` (`artinSchreier_bezout_zero_count`) using `PowerSeries F` local analytic embeddings for **both** unramified points (`y₀ ≠ 0`, via Hensel square root `exists_powerSeries_sqrt`) and smooth 2-torsion points (`y₀ = 0`, via ramified cubic inversion `exists_powerSeries_ramified_x`) plus characteristic-`p` Artin–Schreier power-series lifts (`exists_powerSeries_artinSchreier_root`).
     - Applied `BombieriCurveRing.bombieri_stepanov_point_bound_any_genus` (`g = 2p - 1`) to prove unconditional point upper bounds `S.card ≤ p^{2k} + (4p - 1) p^k - 1` for EVERY `c ∈ K` and EVERY `k ≥ 3` (`artinSchreier_elliptic_affine_le`).
     - Proved **all-`m` additive Hilbert 90** (`additive_hilbert90_all_m`) — explicitly handling **`p ∣ m`** by choosing `θ ∈ K` with `Tr_m(θ) = 1` and shifting by `c_j = -(j * θ) ∈ K` (`j : ZMod p`) — yielding exact Fourier twist decomposition (`twistedEllipticCharSum_eq_twist_fourier`) and the **first unconditional twisted elliptic Bombieri–Stepanov character-sum bound in Lean 4**:
       $$\left\|\sum_{(x, y) \in E(\mathbb{F}_{p^{2k}})} \psi_{2k}(\xi x + \eta y)\right\| \;\le\; (4p + 2)\, p^k \qquad \forall k \ge 3,\; \forall \eta \ne 0$$
       (`twistedEllipticCharSum_bombieri_even_bound`, and concretely on Bitcoin's `y² = x³ + 7` in `secp256k1_twistedEllipticCharSum_bombieri_even_bound`).
     - Fed this unconditional Fence 2 discharge directly into `bombieri_stepanov_langSheaf_master_assembly` to prove:
       - `twistedEllipticCharSum_sharp_m1_of_Lpoly`: assuming **ONLY Fence 1** (`L`-polynomiality of degree `≤ 4`), deduces the **sharp `m = 1` Weil bound `‖S_1(ξ, η)‖ ≤ 4 √p`**!
       - `secp256k1_E1_alpha0_eta_ne_zero_of_Lpoly`: concrete wiring to literal `k • Secp256k1.G` (`k ∈ ZMod n \ {0}`), reducing the `α = 0, η ≠ 0` slice of `HasLangSheafEllipticBound` (`‖∑_{k ≠ 0} ψ(ξ x(kG) + η y(kG))‖ ≤ 4 √p`) on Bitcoin's `secp256k1` **solely** to Fence 1 (`L`-polynomiality of degree `≤ 4`).

2. **Track 11's `n ∣ m` Lang-Cocycle Extension-Degree Gap — COMPLETELY RESOLVED (Front 2):**
   - **Unconditionally proved in Lean 4 (ZERO `n ∤ m` restriction, standard axioms only):**
     - Over `L = AlgebraicClosure K` (`|K| = q = p^m ≥ 5`, **ALL `m ≥ 1`**, including all `n ∣ m` and `p ∣ m`!), proved `langPolyUq q a b z` is monic of exact degree `2q + 1` (`langPolyUq_monic_natDegree`).
     - Proved via Taylor expansion at `coeff 0, 1, 2` (`langPolyUq_rootMult_le_two_or_doubling`) that every `x ∈ K` has `rootMultiplicity ≤ 2` in `langPolyUq q a b z` unless `H(x)` is a non-square in `K` satisfying the exact doubling identity `(3x² + a)² = 4 H(x)(z + 2x)` — which already yields a doubling solution `Q₀ = (x, ±√H(x)) ∈ W(L)` to `Frob_q(Q₀) - Q₀ = P₀`!
     - Otherwise `∑_{x ∈ K} mult_x ≤ 2q < 2q + 1` forces a root `Y ∈ L \ K` (`Y^q ≠ Y`), which lifts via the universal identity `h R² = H(z) = yz² ≠ 0` to `Q = (Y, yz / R) ∈ W(L)` with `Frob_q(Q) - Q = P₀` (`langPt_q_surjective_over_algClosure`).
     - Descending `P := Frob_p(Q) - Q` to `W(K)` via `frob_iter_fix_iff_mem_extPt` proves **`lang_exact_sequence_all_m`** for **EVERY `m ≥ 1`**:
       1. `(tracePt K m).range = (baseChangePt K).range` (`Tr_m : W(K) ↠ W(𝔽_p)` surjective even when `n ∣ m`!),
       2. `(langPt K).range = (tracePt K m).ker` (exact Lang sequence for ALL `m ≥ 1`!),
       3. Exact coset-twisted Lang fiber cardinality (`n` vs `0`) with an explicit section `R : W(𝔽_p) → W(K)`,
       4. Exact all-`m` Lang-character Fourier identity!
     - Specialized concretely to Bitcoin's `Secp256k1.curve` in `secp256k1_lang_exact_sequence_all_m`.

3. **Sharpest Remaining Fences (Explicitly Isolated — NOT Discharged Here):**
   - **Fence 1 (`L`-Function Polynomiality & Degree Bound `D`):** Proving that the sequence `S_m(ξ, η)` (and the Lang+AS sequences for `α ≠ 0` and `G4`) equals `-∑_{ω ∈ R} ω^m` for a multiset `R` of cardinality `≤ D` (`D = 4` for `E1` at `α = 0, η ≠ 0`; `D ∈ {3, 4}` for `E1`; `D ∈ {6, 12, 14}` for `G4`). Track 16 eliminates ALL of Fence 2 for `S_m(ξ, η)` (`α = 0, η ≠ 0`), leaving Fence 1 as the **sole** remaining hypothesis for sharp `m = 1` Weil bounds (`≤ 4√p`).
   - **Higher-Rank Lang + Artin–Schreier Bombieri Curve Rings (`α ≠ 0` on `E1`, and `G4`):** Constructing concrete `BombieriCurveRing` instances (domain, genus, Riemann–Roch, Bézout) on the degree-`n` Lang cover `W_Q → E` (where `n` is the elliptic curve order) and the fibered genus-4 cover for `G4`, then combining with `lang_exact_sequence_all_m` (now already proved for all `m ≥ 1`!).

---

## 2. Complete Index of Proved `[ADVANCE]` Theorems

### Section 1: Self-Contained Bombieri (1973) Engine, Genus-1 Elliptic Core, & Master Assembly

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `BombieriCurveRing.exists_distinct_degInf_basis` | [L305](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L305) | Automatic Weierstrass non-gap basis of `L(m)` with pairwise distinct pole orders. |
| `[ADVANCE]` | `BombieriCurveRing.bombieri_frob_linIndep` | [L399](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L399) | Bombieri's ultrametric Frobenius linear independence over `R^Q` (`deg u_i < Q`). |
| `[ADVANCE]` | `BombieriCurveRing.bombieri_stepanov_point_bound_any_genus` | [L441](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L441) | Arbitrary-genus Bombieri–Stepanov point bound `S.card ≤ Q² + (2g + 1) Q - 1` (`Q > g² + 3g + 1`). |
| `[ADVANCE]` | `EllipticCoordRing.ellBombieri_finrank_eq` | [L1056](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L1056) | Exact genus-1 Riemann–Roch dimension `finrank F (L m) = m` (`m ≥ 1`). |
| `[ADVANCE]` | `EllipticCoordRing.bombieri_twisted_elliptic_affine_le` & `bombieri_elliptic_affine_lower` | [L1101](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L1101), [L1214](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L1214) | Genus-1 Bombieri–Stepanov upper and quadratic-twist lower bounds on `E_aff(𝔽_{p^{2k}})`. |
| `[ADVANCE]` | `galois_twist_upper_to_charSum_and_lower` | [L1276](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L1276) | Bombieri's Galois-twist cancellation from one-sided twist upper bounds to two-sided character-sum bounds. |
| `[ADVANCE]` | `norm_le_sqrt_of_power_sum_arithProg_bound` & `bombieri_stepanov_langSheaf_master_assembly` | [L1304](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L1304), [L1460](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L1460) | Step 3 Cesàro power-sum root descent along any `d₀ k` and master assembly deducing `‖S 1‖ ≤ D √p`. |

### Section 2: Concrete `ArtinSchreierEllipticRing` — Domain, Multiplicative Pole Valuation, Exact Genus `2p - 1` (Front 1A)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `ArtinSchreierEllipticRing.degInf_mul` | [L2029](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2029) | Strict multiplicativity `degInf(u * v) = degInf u + degInf v` via mod-`p` residue separation (`gcd(3, p) = 1`). |
| `[ADVANCE]` | `ArtinSchreierEllipticRing.isDomain_of_ne_zero` | [L2129](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2129) | Proves `IsDomain (ArtinSchreierEllipticRing p F a b ξ η c)` unconditionally for every `p ≥ 5`, `η ≠ 0`, `c ∈ F`. |
| `[ADVANCE]` | `ArtinSchreierEllipticRing.toBombieriCurveRing` | [L2156](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2156) | Complete `BombieriCurveRing` structure (including degree-1 place cancellation `degInf_cancel`) on the Artin–Schreier–elliptic cover. |
| `[ADVANCE]` | `ArtinSchreierEllipticRing.asEllGaps_card_eq` | [L2225](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2225) | Exact gap count `#asEllGaps p = 2p - 1` of the numerical semigroup `⟨3, 2p, 3p⟩` (largest gap `4p - 3`). |
| `[ADVANCE]` | `ArtinSchreierEllipticRing.exists_degInf_eq_of_not_mem_asEllGaps` & `asEll_finrank_ge` | [L2313](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2313), [L2371](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2371) | Explicit monomial realization for every non-gap and exact Riemann–Roch lower bound `finrank F (L m) ≥ m + 1 - (2p - 1)`. |

### Section 3: Exact Galois Norm, `PowerSeries` Bézout Zero-Counting, & Unconditional Point Bounds (Front 1B)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `ArtinSchreierEllipticRing.galoisAut` & `fix_galoisAut_one_iff` | [L2454](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2454), [L2625](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2625) | `ZMod p` Galois automorphisms `t ↦ t + j` and exact fixed-ring theorem `galoisAut 1 u = u ↔ u ∈ range embed`. |
| `[ADVANCE]` | `ArtinSchreierEllipticRing.normToEll`, `normToX`, & `normToX_degree_eq` | [L2741](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2741), [L2751](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2751), [L2756](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2756) | Exact Galois norm `N_{R_c/E₀}(W)` and total norm `normToX W ∈ F[X]` with exact degree `(normToX W).degree = degInf W`. |
| `[ADVANCE]` | `ArtinSchreierEllipticRing.exists_powerSeries_artinSchreier_root`, `exists_powerSeries_sqrt`, `exists_powerSeries_ramified_x` | [L2881](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2881), [L2937](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2937), [L2997](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L2997) | Formal power-series local parameterizations at every smooth affine point (both unramified `y₀ ≠ 0` and 2-torsion `y₀ = 0`). |
| `[ADVANCE]` | `ArtinSchreierEllipticRing.artinSchreier_bezout_zero_count` | [L3294](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L3294) | Exact Bézout zero-counting `S.card * r ≤ degInf W` on `ArtinSchreierEllipticRing` via `(X - x₀)^{m_x} ∣ normToX W`. |
| `[ADVANCE]` | `ArtinSchreierEllipticRing.artinSchreier_elliptic_affine_le` | [L3524](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L3524) | Unconditional Bombieri–Stepanov upper bound `S.card ≤ p^{2k} + (4p - 1) p^k - 1` on `C_c(𝔽_{p^{2k}})` for ALL `c ∈ K` and `k ≥ 3`. |

### Section 4: All-`m` Additive Hilbert 90, Twisted Elliptic Character Sum, & Concrete `secp256k1` Wiring (Front 1C)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `additive_hilbert90_all_m` | [L3718](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L3718) | Exact all-`m` (`p ∣ m` included!) additive Hilbert 90: surjectivity of `Tr_m : K ↠ 𝔽_p`, `ker(Tr_m) = im(Frob - id)`, and `p`-vs-`0` fiber counts using `c_j = -(j * θ)`. |
| `[ADVANCE]` | `twistedEllipticCharSum_eq_twist_fourier` | [L3882](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L3882) | Exact Fourier decomposition `S_m(ξ, η) = p⁻¹ ∑_{j : ZMod p} ψ(j) · |C_{c_j}(K)|` for ALL `m ≥ 1` (including `p ∣ m`). |
| `[ADVANCE]` | `twistedEllipticCharSum_bombieri_even_bound` | [L4001](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L4001) | **HEADLINE (ZERO COHOMOLOGY, ZERO `L`-SERIES):** Unconditional `‖S_{2k}(ξ, η)‖ ≤ (4p + 2) p^k` for ALL `k ≥ 3`, ALL smooth `E`, ALL `η ≠ 0`. |
| `[ADVANCE]` | `twistedEllipticCharSum_sharp_m1_of_Lpoly` | [L4085](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L4085) | Reduces the sharp `m = 1` bound `‖S_1(ξ, η)‖ ≤ 4 √p` SOLELY to Fence 1 (`L`-polynomiality of degree `≤ 4`). |
| `[ADVANCE]` | `secp256k1_twistedEllipticCharSum_bombieri_even_bound` | [L4192](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L4192) | Unconditional twisted elliptic Bombieri–Stepanov bound specialized concretely to Bitcoin's `Secp256k1` (`y² = x³ + 7`, `k ≥ 3`, `η ≠ 0`). |
| `[ADVANCE]` | `secp256k1_E1_alpha0_eta_ne_zero_of_Lpoly` | [L4375](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L4375) | Concrete wiring to literal `k • Secp256k1.G`: reduces `‖∑_{k ≠ 0} ψ(ξ x(kG) + η y(kG))‖ ≤ 4 √p` (`η ≠ 0`) SOLELY to Fence 1 (`D ≤ 4`). |

### Section 5: Complete Resolution of Track 11's `n ∣ m` Lang-Cocycle Extension-Degree Gap (Front 2)

| Tag | Lean Declaration | Line | Description |
|---|---|---:|---|
| `[ADVANCE]` | `frob_q_fix_iff_mem_field` | [L4418](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L4418) | Exact fixed-field theorem `y^{|K|} = y ↔ y ∈ range (algebraMap K L)` for any finite field `K` and extension `L/K`. |
| `[ADVANCE]` | `langPolyUq_monic_natDegree` | [L4800](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L4800) | Proves `langPolyUq q a b z` is monic of exact degree `2q + 1` for EVERY `q = p^m` (`p ≥ 5, m ≥ 1`). |
| `[ADVANCE]` | `langPolyUq_rootMult_le_two_or_doubling` | [L4918](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L4918) | Proves every `x ∈ K` has `rootMultiplicity ≤ 2` in `langPolyUq q a b z` unless `x` already gives a doubling solution to `Frob_q Q - Q = P₀`. |
| `[ADVANCE]` | `langPt_q_surjective_over_algClosure` | [L5094](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L5094) | Surjectivity of `Frob_q - id` onto nonzero `W(K)` over `AlgebraicClosure K` via `2q < 2q + 1` root counting + `h R² = yz²` lift. |
| `[ADVANCE]` | `lang_exact_sequence_all_m` | [L5396](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L5396) | **HEADLINE (ALL `m ≥ 1`, `n ∣ m` & `p ∣ m` INCLUDED!):** Proves `im(Tr_m) = W(𝔽_p)`, `im(langPt K) = ker(Tr_m)`, exact `n`-vs-`0` coset fiber counts, and exact all-`m` Lang-character Fourier identity! |
| `[ADVANCE]` | `secp256k1_lang_exact_sequence_all_m` | [L5662](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean#L5662) | Concrete instantiation of `lang_exact_sequence_all_m` on Bitcoin's `Secp256k1.curve` for ALL `m ≥ 1` (including `Secp256k1.n ∣ m` and `Secp256k1.p ∣ m`). |

---

## 3. Verbatim `#print axioms` Audit Output

Captured directly from `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean --stdin < RhoFloor/Frontier/Track16.lean` (exit code `0`, `0` errors, `0` warnings, `14.1s` wall time):

```text
'RhoFloor.Frontier.Track16.BombieriCurveRing.bombieri_stepanov_point_bound_any_genus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.EllipticCoordRing.bombieri_twisted_elliptic_affine_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.EllipticCoordRing.bombieri_elliptic_affine_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.ArtinSchreierEllipticRing.degInf_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.ArtinSchreierEllipticRing.isDomain_of_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.ArtinSchreierEllipticRing.toBombieriCurveRing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.ArtinSchreierEllipticRing.asEllGaps_card_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.ArtinSchreierEllipticRing.asEll_finrank_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.ArtinSchreierEllipticRing.normToX_degree_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.ArtinSchreierEllipticRing.artinSchreier_bezout_zero_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.ArtinSchreierEllipticRing.artinSchreier_elliptic_affine_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.additive_hilbert90_all_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track16.twistedEllipticCharSum_eq_twist_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.twistedEllipticCharSum_bombieri_even_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.twistedEllipticCharSum_sharp_m1_of_Lpoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.secp256k1_twistedEllipticCharSum_bombieri_even_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.secp256k1_E1_alpha0_eta_ne_zero_of_Lpoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.frob_q_fix_iff_mem_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track16.langPolyUq_monic_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track16.langPolyUq_rootMult_le_two_or_doubling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track16.langPt_q_surjective_over_algClosure' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track16.lang_exact_sequence_all_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track16.secp256k1_lang_exact_sequence_all_m' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
