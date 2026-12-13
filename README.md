# Bitcoin Math (Private Working Superset)

Private superset of our Lean 4 formalizations, research tracks, manuscripts, and experimental scripts across elliptic-curve / Bitcoin cryptography, finite-field arithmetic, Boolean/algebraic circuit complexity, and quantum/tensor lower bounds.

> **Scope note:** None of these packages establish zero-day breaks of deployed cryptography. Every formal Lean theorem explicitly states its circuit model, inputs, and hypotheses. Several frontier tracks (`Track15`–`Track17`) inside `rhofloor/` are active work-in-progress snapshots.

---

## Quick Map

### 1. Standalone Lean 4 Packages (Bitcoin, PQ, Binary Fields, Full-Basis)
| Package | Contents |
| --- | --- |
| [bitcoin-3338-pq-suite](bitcoin-3338-pq-suite/) | Curve arithmetic, quantum query bounds, and formal models for post-quantum signatures and Bitcoin migration |
| [gf2n-aes-gcm-mc](gf2n-aes-gcm-mc/) | Multiplicative complexity of binary-field multiplication (AES, GCM, B-233, B-283) |
| [b2-4n-floor-full](b2-4n-floor-full/) | Full-basis circuit lower bounds, explicit affine dispersers, and original curve pullback results |

### 2. Full Working Research Monorepo (`rhofloor/`)
Complete snapshot of our main Lean 4 workspace (with `RhoFloor/Frontier/` tracks and `sketches/frontier_tracks/` notes, proofs, and scripts):

- **Elliptic Curves, `secp256k1`, NIST `a = -3` Curves (e.g. P-521), & Bombieri–Stepanov**
  - [Track6.lean](rhofloor/RhoFloor/Frontier/Track6.lean) — Paired-sine & `c = 1/10` non-generic circuit floors (`secp256k1`: `85.8M` `G4+E1`, `73.8M` `G4`-only, `MAJ ∘ Poly₂ ≥ 13`, `SYM ∘ AND₂ ≥ 166`, compressed-key inheritance, `132.3M` `g_min`), Walls 6A/6B, and Bombieri–Stepanov Step 1 `(U_z, B_z)` clearing.
  - [Track11.lean](rhofloor/RhoFloor/Frontier/Track11.lean) — Concrete `secp256k1` wiring (Hasse, cofactor `1`, `∀ x, x³ + 7 ≠ 0`, 4-element chord+doubling shift fiber, plus `a = -3` Weierstrass support), pure-abscissa `E1` (`3√p`) / `G4` (`12√p`), and Bombieri (1973) arbitrary-genus polynomial-method engine.
  - [Track16.lean](rhofloor/RhoFloor/Frontier/Track16.lean) — Unconditional twisted elliptic Bombieri–Stepanov (`ArtinSchreierEllipticRing`: `|S_{2k}(ξ, η)| ≤ (4p + 2) p^k` for `p ≥ 5, k ≥ 3, η ≠ 0`) and all-`m` Lang exact sequence (`WIP`: finishing referee polish).
  - [Track7.lean](rhofloor/RhoFloor/Frontier/Track7.lean) — Three-bead echoes, sliding-triangle parabola-determinant geometry, and Rim Walls.
- **Multiplicative Complexity & Algebraic / Matrix Multiplication Circuits**
  - [Track13.lean](rhofloor/RhoFloor/Frontier/Track13.lean) — Exact unrestricted `MC(𝔽₂[t]/(t⁴)) = MC(𝔽₂[x]/(x⁴ + 1)) = 8`, verified 100% inside the Lean 4 kernel with analytic Pfaffian proof.
  - [Track12.lean](rhofloor/RhoFloor/Frontier/Track12.lean) & [Track8.lean](rhofloor/RhoFloor/Frontier/Track8.lean) — Polarized degree-3 & unbounded affine-stepped `MM_n` lower bounds (`liminf t/n² ≥ 1/4` for `m = o(n^{9/4})` under external `ω_{𝔽₂} = 9/4`), structured degree-4 peeling, and sharp walls.
  - [Track14.lean](rhofloor/RhoFloor/Frontier/Track14.lean) & [Track10.lean](rhofloor/RhoFloor/Frontier/Track10.lean) — Adaptive bilinear surjectivity (`b = m + 2r`), sharp `X * Yᵀ` cover (`≥ q^{b-m+1}`), exact `𝔽₂` quadratic-sheet covers (`4/3` two-sided vs partition ratio), and multilinear Tao slice-rank equivalence.
  - [SpaDay.lean](rhofloor/RhoFloor/Frontier/SpaDay.lean) — Quadratic rigidity formalization, `MC(TruncMul₃) = MC(Cross₃) = 5`, `MC(F2MM₂) = 7`.
  - [Track9.lean](rhofloor/RhoFloor/Frontier/Track9.lean) — Affine-MVEE optimality (`ℝ^{65}` and 18-guard `ℝ^{258}` walls), polar-cone climber trace bound, and `ℝ⁴` Fence 9.
  - Active WIP snapshots: [track15_det3_and_truncmul5](rhofloor/sketches/frontier_tracks/track15_det3_and_truncmul5/) and [track17_polarized_fence_and_odd_covers](rhofloor/sketches/frontier_tracks/track17_polarized_fence_and_odd_covers/).

### 3. Mirrors of Public Releases (`public-mirrors/`)
- [public-mirrors/math](public-mirrors/math/) — Mirror of public `futurepaul/math` (`mul-mc-all-n`, `mul-mc-finite-ladder`, `apsp-seth-tropical-n3`, and the 33-page compiled manuscript [paper.pdf](public-mirrors/math/paper/paper.pdf)).
- [public-mirrors/mathadjacent](public-mirrors/mathadjacent/) — Mirror of public `futurepaul/mathadjacent` (`crossing-width-free-fermion` for BTN swap-tensor crossing floors, `algebraic-rigidity-and-ips`, `b2-4n-floor`, `b2-superlinear-distinctness`, `razborov-smolensky-ac0p`).

### 4. Interactive Visual Reference
- [periodic_table_of_circuits.html](periodic_table_of_circuits.html) — Open in any browser for an interactive periodic table mapping the circuit classes, thresholds, and verified bounds across this repo.

---

## Building & Auditing

Each standalone Lean package pins its Lean toolchain and Mathlib revision. From a package directory, fetch the Mathlib cache with `lake exe cache get`, then run:

```sh
LEAN_NUM_THREADS=2 taskset -c 0-3 lake build Challenge Solution Audit
```

For individual frontier modules inside `rhofloor/`, check a single file cleanly with:

```sh
cd rhofloor && lake env lean RhoFloor/Frontier/Track11.lean
```

See [PROOF.md](PROOF.md) for the standalone package proof boundaries and audit procedure.
