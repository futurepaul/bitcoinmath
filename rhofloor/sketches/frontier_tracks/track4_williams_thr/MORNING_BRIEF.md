# Track 4 Morning Coffee Brief (Revised After `gpt-6.3-astra` Audit)

Good morning Paul — here is the straight, zero-hype overnight verdict for **Track 4** (Williams's `#SAT` / `Gap-UNSAT` route for `THR ∘ THR` and depth-3 `TC⁰`).

**The short version:** Sending our first draft to `gpt-6.3-astra` for hostile refereeing was a **huge save**. Astra ruthlessly disproved our algorithmic peeling claim (**Theorem 3A — completely withdrawn**) and caught subtle bugs in the geometry proofs — AND simultaneously handed us a **strictly stronger adaptive geometric counterexample hitting `54.67%` negative pairs (above Williams's 50% threshold!)**. Right now we have **no new `THR ∘ THR` algorithm or circuit lower bound** (`NEXP ⊄ THR ∘ THR` remains wide open), but we do have a clean, verified geometric barrier note ([PROOF_DRAFT.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/PROOF_DRAFT.md)) backed by exact-hypothesis tests ([eraser7_verified_mub_barriers.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser7_verified_mub_barriers.py)).

---

## 1. What Survived — and Got Stronger (Your "Look From Above" Idea Tested Hard!)

In Round 2, you suggested looking at the low-dimensional arrow-and-shield room (`U, V ⊂ S^{R-1}`) "from above" — finding extreme silhouette vectors along SVD axes, tilted axes, mean directions, or Multiplicative Weights Updates (`MWU`) in `O(N · poly(R))` time instead of checking all `N²` pairs.

**The geometric barrier we proved (Theorem 1, upgraded via `gpt-6.3-astra`'s refinement):**
Even when **strictly more than 50%** of all arrow–shield pairs are negative (Williams's exact `Gap-UNSAT` regime!), an adversary can construct explicit point clouds in `R = d + 3` dimensions (at `q = 8, R = 67`, reaching **`54.6726%` negative pairs** at `M = 72, N = 9,348` and approaching **`56.25%`** as `M → ∞`) using row-deleted real Mutually Unbiased Bases (MUBs; classical constructions due to Guruswami–Lee–Razborov and Kodalen §7, adapted here to the camera model):
- **Safe decoy ring:** A tiny ring of `2d + 4` strictly safe vectors (positive inner product with *every* vector on the opposite side) stands slightly taller and wider along every coordinate axis than the `2dM` guilty MUB vectors hiding inside.
- **Zero horizontal drift, exact simple spectrum:** Deleting the common constant row of two signed real MUBs gives unit vectors with **exact zero horizontal mean**, isotropic diagonal Gram `d/(d-1)(I - eeᵀ)`, and an asymmetric two-point cross-Gram `{-1/(q+1), +1/(q-1)}` with `(q+1)/(2q) > 50%` negative pairs; combining this centered block with the distinct-height coordinate-axis safe ring and auxiliary pairs yields the complete lifted cloud's exact diagonal Gram matrix with strictly distinct positive eigenvalues.
- **What gets fooled:** Every one of the `2R` uniquely determined SVD principal axes, every **nonzero** tilted direction in every coordinate–height plane, `MeanCam`, and `MWU` for *every* number of iterations `T ≥ 1` (with any positive step sizes) returns **exclusively strictly safe vectors**.
- **Oblivious banks (Theorem 2, repaired):** For any two (possibly distinct) fixed oblivious horizontal camera banks of size up to `2^{Θ(√R)}`, a Haar-rotated pair of real MUBs similarly hides `> 50%` negative pairs (`51.26%` verified at `R = 1,027, K = 3, N = 3,081`). Importantly, **adaptive SVD breaks Theorem 2's oblivious cloud** (`2,041` strict guilty catches plus `2` ties on the unused auxiliary axis, out of `2,054` signed eigenvectors). By contrast, Theorem 1's centered-simplex lift is *sufficient* (though row deletion is not strictly necessary — undeleted MUBs can also be lifted) to give exactly vertical means and diagonal Gram matrices that defeat adaptive SVD and MWU as well.

**Honest scope caveat (important!):**
Theorem 1 repeats each guilty MUB vector `2M ≥ 18q` times, and our `q = 32` Theorem 2 verification uses `M = 3` copies (though Theorem 2's hypotheses also permit `M = 1` with zero repetition, e.g. `q = 64, K = 1, N = 4,101`). For clouds with multiplicity, deduplication exposes the repeated guilty cluster, and even with distinct unit vectors every point exposes itself along its own direction. So Theorems 1 & 2 are **restricted-model barriers** against overhead silhouette / spectral / MWU cameras — **not** general subquadratic lower bounds for `Batch-LTF`.

---

## 2. What Astra Killed (And Why That Was a Huge Save)

1. **Theorem 3A (top-gate Servedio peeling for `n^{4/3}` `THR ∘ THR`) — WITHDRAWN:**
   - Astra broke the proof with **three concrete counterexamples and one incomplete algorithmic argument**: (a) dropping a `2^{k*}` union-bound factor on input-dependent head patterns (`31/32` actual error vs. `1/16` claimed), (b) replacing a long-head tail with its mean even when the threshold sits on that mean (or after prepending dummy constant-1 head gates), (c) RMS weight rounding reversing every output on 100 constant-1 gates without independence, and (d) an incomplete FMM/batching/derandomization sketch (plus `α = 1/2` gives no automatic `2^{n^ε}` saving and the `2.42×` figure was misapplied).
   - **Even more important (December 2026 literature check):** For *unrestricted* `THR ∘ THR` (no anti-concentration promise at all!), **Tamaki (2016)** already gives exact `#SAT` beating brute force through `n^{4/3}`, **Alman–Chan–Williams (FOCS 2016)** handles `n^{2-δ}` bottom LTFs, and **Chen–Tal–Wang (STOC 2026)** achieves deterministic vanishing-error CAPP for XORs of two unrestricted `n^{2.5-γ}`-size `THR ∘ THR` circuits (yielding `E^{NP} ⊄ SIZE_{THR ∘ THR}(n^{2.5-γ})`). Furthermore, because the representation promise is not closed under variable restrictions, the proposed lower-bound transfer to `NEXP` is unjustified.
2. **Broken Cantelli remark & SVD rank-64 claim — WITHDRAWN:**
   - Our earlier claim that exceeding 50% negative pairs requires a nonzero horizontal mean was flatly disproved by Astra's centered-simplex construction (exact zero mean, `54.67%` negative!).
   - Our earlier claim that rank-64 SVD could not tell `G5_YES` from `G5_NO` was falsified: Astra found exact negative-count mismatches at rank 12 (`3,347 vs. 3,349`) and 10 other ranks.

---

## 3. What Remains of `G5` (Proposition 3 — Narrowed to Fixed-Step Rounding Fragility)

We kept a cleanly repaired, narrowly stated **Proposition 3** illustrating a specific pitfall:
- Using `3r` strictly distinct cuts of the single injective linear form `ℓ(x) = ∑ 2^j x_j`, we get a depth-2 `THR ∘ THR` pair (`C_YES` accepting **100%**, `C_NO` accepting **exact 50.0000%**) whose top gate is `1/√(2r)`-regular and whose bottom-gate covariance is provably **full rank `3r`** (unit lower-triangular proof; unlike our earlier `G4` example, which Astra showed had singular rank-5 covariance).
- Under naive fixed-step weight-only rounding with step `η > 2 max u_k`, the two circuits collapse pointwise **if and only if** neither rounded plateau `r M~` nor `(r+1) M~` lands in `[Θ_YES, Θ_NO)`. (For example, `η = 350,000` collapses, while Astra's `η = 800,000` and exact divisor `η = 250,000 = M/4` both preserve distinguishability!)
- **Takeaway:** Regularity plus full-rank covariance alone does *not* immunize `THR ∘ THR` against misaligned weight rounding — though exact arithmetic and well-aligned grids distinguish `G5` immediately.

---

## 4. Honest Bottom Line for Next Steps

- **Where Track 4 actually stands:** We have a crisp, self-contained **geometric barrier result** (`PROOF_DRAFT.md`, ready for fresh `gpt-6.3-astra` re-verification) showing that overhead silhouette cameras (`SVD`, coordinate tilts, `Mean`, `MWU`) fail above the `50%` gap threshold on MUB clouds — **not** a breakthrough on `THR ∘ THR` `#SAT` or `NEXP ⊄ THR ∘ THR`.
- **Where the real frontier sits if we keep pushing Track 4:** Pushing past Chen–Tal–Wang's `n^{2.5-γ}` CAPP frontier for unrestricted `THR ∘ THR` requires genuinely new tools (beyond naive top-gate weight rounding or overhead silhouette projections) that handle correlated exponential-weight gates *and* satisfy Chen–Williams's restriction/XOR closure — or, on the geometric side, testing whether deduplicated / multiplicity-aware deterministic `Batch-LTF` algorithms beat `O(N²)` on MUB clouds.
