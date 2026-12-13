# `b2-superlinear-distinctness`: Unconditional Superlinear Full-`B_2` Boolean Circuit Lower Bounds for Explicit Element Distinctness

> **Lean Toolchain:** `leanprover/lean4:v4.34.1` · **Mathlib4:** `d13f23b723b8a846827a245b89c10fc7d3f11612` (matching `openai/math` commit `0a7d702ba7`)
> **Verification Standard:** Self-contained Lean 4 package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`). Zero `sorry` outside `Challenge.lean`, zero custom `axiom`, zero `native_decide`; all 8 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, verified with `lake build Challenge`, `lake build --wfail B2SuperlinearDistinctness Solution`, direct `lake env lean -DwarningAsError=true Audit.lean`, and `lake env leanchecker --fresh Solution`.
> **Attribution & Provenance:** The underlying superlinear trivalent tensor-network lower bound for Element Distinctness over finite fields (`OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full`) is vendored **unmodified** under [`OAI/`](./OAI/) from OpenAI's [`openai/math`](https://github.com/openai/math) repository (Apache-2.0, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`; see [`NOTICE`](./NOTICE)). The general Boolean-circuit implication of OpenAI's Element Distinctness tensor-network lower bound was observed on November 25, 2026 by Or Zamir and Ryan Williams (and reported in December 2026), with earlier independent Lean 4 derivations by [Daniel Weis](https://github.com/danielweis/list-distinctness-circuits) and [Rickard Robin](https://github.com/rille111/matmul-9-4-listdistinct). All files outside `OAI/` — the pure-Mathlib4 full-`B_2` Boolean circuit interface (`Challenge.lean`), linear-size single-output `B2Circuit` → trivalent `Diagram`/`Net` compiler (`B2ToNet.lean`), all-input-lengths padding, batch circuit corollaries, explicit quadratic `B_2` upper bounds, and non-constancy proofs — are authored by Paul Miller with AI assistance and mechanically verified in Lean 4.

---

## Abstract

We formalize in Lean 4 an **unconditional superlinear circuit-size lower bound** against unrestricted general Boolean circuits over the **full 16-gate binary basis $B_2$** (arbitrary fan-out, arbitrary depth, free Boolean constants `0`/`1`) for an explicit executable single-output Boolean function family (`paddedDistinctness n`, derived from Element Distinctness on $2^w$ records of $2w$ bits):

$$\exists \sigma > 0,\quad \exists N_0,\quad \forall n \ge N_0,\quad \forall C : \mathrm{B2Circuit}\;n\;1,\quad C \text{ computes } \mathrm{paddedDistinctness}\;n \implies n \cdot (\ln n)^\sigma \le \lvert C\rvert.$$

In particular, for **every** linear constant $c \in \mathbb{R}$, every unrestricted full-$B_2$ circuit computing `paddedDistinctness n` has size strictly greater than $c \cdot n$ for all sufficiently large $n$ (`paddedDistinctness_b2_size_beats_every_linear_constant`), unconditionally surpassing every linear-size $c \cdot n$ circuit lower bound (including the $4n - O(\log n)$ barrier of affine-disperser gate elimination). We also formalize:

1. **Linear-Size Single-Output Full-$B_2$ Circuit to Trivalent Tensor Network Compiler (`B2ToNet.lean`):** Any single-output full-16-gate circuit $C : \mathrm{B2Circuit}\;N\;1$ compiles over **any field $F$** into a trivalent directed multigraph `Diagram F (word N) .unit` (and via `OAI.LinearAlgebra.MatrixExponent.Diagram.net` into `Net F`) with **exact vertex count $4\lvert C\rvert + 2N + 6$** via uniform fan-out copy chains, terminal discard sinks, and a single output-pinning vertex. Whenever $C : \mathrm{B2Circuit}\;(t \cdot \mathrm{listBits}\;w)\;1$ computes `batchElementDistinctnessAnd w t`, pre-composing with an explicit zero-cost structural rewiring (`listsFlatEquiv w t`) yields `Realizes F w t (4 * C.size + 3 * t * listBits w + 6)` (`realizes_of_b2Circuit_batchAnd`). Multi-output $t$-output circuits reduce to this single-output case via `B2Circuit.conjOutputs`, adding $t$ AND gates.
2. **All-Input-Lengths Single-Output and Batch Superlinear Lower Bounds (`SuperlinearBound.lean`):** Instantiating OpenAI's vendored `OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full` at $F = \mathbb{F}_2$ (`ZMod 2`) yields unconditional superlinear lower bounds for:
   - Single-output `elementDistinctness w` on $N = 2w \cdot 2^w$ bits ($\ge N \cdot w^\sigma$),
   - All-input-lengths `paddedDistinctness n` for **every** $n \ge N_0$ ($\ge n \cdot (\ln n)^\sigma$, beating every $c \cdot n$),
   - Single-output conjunction `batchElementDistinctnessAnd w t` and $t$-output `batchElementDistinctness w t` across all batch sizes $1 \le t \le 2^{w^{1+\sigma}}$ ($\ge t \cdot \mathrm{listBits}(w) \cdot w^\sigma$).
3. **Explicit Quadratic `B_2` Upper Bounds and Non-Constancy (`UpperBound.lean`):** For every $w \in \mathbb{N}$ and every $n \in \mathbb{N}$, we construct explicit `B2Circuit`s of size at most $4 \cdot (\mathrm{listBits}\;w)^2$ and $4n^2$ computing `elementDistinctness w` and `paddedDistinctness n` exactly (directly witnessing non-vacuity of Theorems 1–3 and membership in $\mathsf{SIZE}(4n^2)$; batch witnesses for Theorems 4–5 of sizes $\le 4 t (\mathrm{listBits}\;w)^2$ and $\le t(4 (\mathrm{listBits}\;w)^2 + 1)$ follow directly by parallel juxtaposition / conjunction, though not exported as separate headline theorems in `Challenge.lean`), and prove `paddedDistinctness n` is non-constant for every $n \ge 4$.

---

## Attribution and Prior Work

| Source | Contribution | Role in This Package |
|---|---|---|
| **OpenAI (`openai/math`, Apache-2.0, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`)** | Proved in Lean 4 that for an existential $\eta > 0$ and all sufficiently large widths $w$, any exact trivalent bit tensor network over any finite field $F$ realizing $t$ independent copies of Element Distinctness on $N = 2w \cdot 2^w$ bits (for $1 \le t \le 2^{w^{1+\eta}}$) requires size $> t N w^\eta$ (`OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList_full`), together with `OAI.LinearAlgebra.MatrixExponent.Diagram.net` (in module `Diagram.Present`) | **Vendored unmodified** in [`OAI/`](./OAI/) (309 files, 168,333 LOC, pure Mathlib4); instantiated here at $F = \mathbb{F}_2$ (`ZMod 2`) |
| **Or Zamir & Ryan Williams (November 25, 2026 observations; December 2026 reporting)** | Observed that OpenAI's finite-field trivalent tensor-network lower bound for Element Distinctness implies an unconditional $\Omega(n (\log n)^\sigma)$ general Boolean circuit lower bound over $B_2$ for an explicit problem in $\mathsf{P}$ | **Motivation & theorem target** formalized end-to-end here for unrestricted `B2Circuit` |
| **Daniel Weis ([`list-distinctness-circuits`](https://github.com/danielweis/list-distinctness-circuits)) & Rickard Robin ([`matmul-9-4-listdistinct`](https://github.com/rille111/matmul-9-4-listdistinct))** | Earlier independent Lean 4 derivations connecting `openai/math`'s list-distinctness hardness to superlinear Boolean circuit lower bounds | **Independent prior formalizations** acknowledged in [`formalization.yaml`](./formalization.yaml) |
| **Om Swostik Mishra & Rahul Santhanam (`ECCC TR26-260`, rev. 1, November 3, 2026)** | Prior explicit full-$B_2$ linear-size record $4n - O(\log n)$ via affine-disperser gate elimination | **Background lineage** strictly surpassed asymptotically by Theorem 3 ($c \cdot n < \lvert C\rvert$ for every $c \in \mathbb{R}$) |
| **Original in `b2-superlinear-distinctness` (outside `OAI/`)** | Pure-Mathlib4 full-$B_2$ circuit interface (`Challenge.lean`), exact linear-size single-output `B2Circuit` → trivalent `Diagram`/`Net` compiler (`4 * C.size + 2 * N + 6` vertices) with structural `listsFlatEquiv` indexing bridge, all-lengths `paddedDistinctness`, multi-output/conjunction batch lower bounds, explicit $\le 4n^2$ `B2Circuit` upper bounds, and non-constancy | **Mechanically proved with `0 sorry` and verified with `--wfail`, direct `Audit.lean`, and `leanchecker --fresh`** |

### Scope Disclosure (Page 1)

* **Derived existential exponents and thresholds:** Upstream `BatchDescent.manyList_full` provides an existential $\eta > 0$ for sufficiently large widths $w$. Our circuit proofs derive $\sigma := \eta / 2$ and a derived threshold $W_0$ in Theorems 1, 4, and 5; halve the exponent again to $\sigma := \eta / 4$ with a derived length threshold $N_0$ in Theorem 2; and in Theorem 3 quantify universally over $c \in \mathbb{R}$ with a $c$-dependent threshold $N_0(c)$. Neither a concrete numerical exponent nor a concrete numerical threshold is computed.
* **Executable definitions vs. classical proof foundations and TM runtime:** `elementDistinctness`, `maxDistinctnessW`, `paddedDistinctness`, `batchElementDistinctness`, and `batchElementDistinctnessAnd` are all **executable Lean 4 definitions** (no `noncomputable` annotations and no explicit `Classical.choose` witness extraction in their definitions), and Theorems 6–7 prove explicit $\le 4n^2$ `B2Circuit` upper bounds inside Lean (`SIZE(4n²)`). Note that Mathlib's finite-function equality/decidability machinery transitively references `Classical.choice` in proof terms (as reported by `#print axioms`), and we do **not** formalize a Turing-machine model or uniform polynomial-time runtime bound inside Lean; membership of Element Distinctness in deterministic $\mathsf{P}$ is standard informal mathematical context outside the formalized statements.
* **Circuit model and free negations:** `B2Circuit n m` allows all 16 binary operations `Bool → Bool → Bool` at unit cost `1`, arbitrary fan-out, arbitrary depth, and free Boolean constants `B2Wire.const b` (`0` gates). Free input negations can be absorbed into consuming binary gates (`B2Op`), while complementing an unconsumed direct-input output wire or an arbitrary output wire takes at most `1` gate per output — hence at most `1` extra gate for single-output circuits ($m = 1$) and at most $t$ extra gates for $t$-output circuits ($m = t$), leaving all superlinear bounds unaffected (since $t \le \frac{1}{4} t \cdot \mathrm{listBits}(w)$ for $w \ge 1$).
* **Toolchain and verification note:** This package uses `leanprover/lean4:v4.34.1` and Mathlib4 `d13f23b723b8a846827a245b89c10fc7d3f11612` so that all 309 vendored `OAI/` files compile byte-for-byte unmodified. Because `lake comparator` was introduced in later Lean 4 releases, local kernel verification builds `Challenge`, builds `B2SuperlinearDistinctness` and `Solution` with `--wfail`, runs `Audit.lean` **directly** via `lake env lean -DwarningAsError=true Audit.lean` (avoiding stale Lake caching across dynamic `importModules`), and runs `lake env leanchecker --fresh Solution`. A standard [`comparator.json`](./comparator.json) and [`formalization.yaml`](./formalization.yaml) v0.4 are included alongside them.

---

## Headline Theorems (8 in [`Challenge.lean`](./Challenge.lean))

| # | Lean Declaration (`B2SuperlinearDistinctness.*`) | Statement Summary | Defining File |
|---|---|---|---|
| 1 | `elementDistinctness_b2_size_superlinear` | $\exists \sigma > 0, \exists W_0, \forall w \ge W_0, \forall C$ computing `elementDistinctness w`, $\mathrm{listBits}(w) \cdot w^\sigma \le \lvert C\rvert$ | [`SuperlinearBound.lean`](./B2SuperlinearDistinctness/SuperlinearBound.lean) |
| 2 | `paddedDistinctness_b2_size_superlinear_all_n` | $\exists \sigma > 0, \exists N_0, \forall n \ge N_0, \forall C$ computing `paddedDistinctness n`, $n \cdot (\ln n)^\sigma \le \lvert C\rvert$ | [`SuperlinearBound.lean`](./B2SuperlinearDistinctness/SuperlinearBound.lean) |
| 3 | `paddedDistinctness_b2_size_beats_every_linear_constant` | $\forall c \in \mathbb{R}, \exists N_0, \forall n \ge N_0, \forall C$ computing `paddedDistinctness n`, $c \cdot n < \lvert C\rvert$ | [`SuperlinearBound.lean`](./B2SuperlinearDistinctness/SuperlinearBound.lean) |
| 4 | `batchElementDistinctnessAnd_b2_size_superlinear` | $\exists \sigma > 0, \exists W_0, \forall w \ge W_0, \forall 1 \le t \le 2^{w^{1+\sigma}}, \forall C$ computing `batchElementDistinctnessAnd w t`, $t \cdot \mathrm{listBits}(w) \cdot w^\sigma \le \lvert C\rvert$ | [`SuperlinearBound.lean`](./B2SuperlinearDistinctness/SuperlinearBound.lean) |
| 5 | `batchElementDistinctness_b2_size_superlinear` | $\exists \sigma > 0, \exists W_0, \forall w \ge W_0, \forall 1 \le t \le 2^{w^{1+\sigma}}, \forall C : \mathrm{B2Circuit}\;(t \cdot \mathrm{listBits}\;w)\;t$ computing `batchElementDistinctness w t`, $t \cdot \mathrm{listBits}(w) \cdot w^\sigma \le \lvert C\rvert$ | [`SuperlinearBound.lean`](./B2SuperlinearDistinctness/SuperlinearBound.lean) |
| 6 | `elementDistinctness_b2_size_upper_bound` | $\forall w, \exists C : \mathrm{B2Circuit}\;(\mathrm{listBits}\;w)\;1,\; \lvert C\rvert \le 4 (\mathrm{listBits}\;w)^2$ computing `elementDistinctness w` | [`UpperBound.lean`](./B2SuperlinearDistinctness/UpperBound.lean) |
| 7 | `paddedDistinctness_b2_size_upper_bound` | $\forall n, \exists C : \mathrm{B2Circuit}\;n\;1,\; \lvert C\rvert \le 4 n^2$ computing `paddedDistinctness n` | [`UpperBound.lean`](./B2SuperlinearDistinctness/UpperBound.lean) |
| 8 | `paddedDistinctness_nonconstant` | $\forall n \ge 4, \exists x, y,\; \mathrm{paddedDistinctness}\;n\;x = \mathrm{true} \land \mathrm{paddedDistinctness}\;n\;y = \mathrm{false}$ | [`UpperBound.lean`](./B2SuperlinearDistinctness/UpperBound.lean) |

---

## Package Layout

| Path | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 241 | Pure-Mathlib4 statement interface (17 public definitions, 1 proved helper lemma `listBits_maxDistinctnessW_le`, and 8 `sorry`-stubbed headline theorems; zero local imports) |
| [`Solution.lean`](./Solution.lean) | 8 | Solution root re-exporting all 8 proved theorems in `B2SuperlinearDistinctness` |
| [`Audit.lean`](./Audit.lean) | 284 | Direct-execution `#print axioms` audit and whole-module `Challenge` vs. `Solution` check (145 `Challenge` declarations scanned for root locality, Mathlib4 import allowlist, `@[implemented_by]`/`@[extern]` overrides, custom axioms/opaques, and Challenge helper foundations via `value? (allowOpaque := true)`; 134 non-private non-headline declarations and 8 headline theorem statements matched up to alpha-structural `Expr` + `BinderInfo` equality ignoring binder names and `mdata`) |
| [`B2SuperlinearDistinctness.lean`](./B2SuperlinearDistinctness.lean) | 13 | Library root importing all 5 authored submodules |
| [`B2SuperlinearDistinctness/Defs.lean`](./B2SuperlinearDistinctness/Defs.lean) | 133 | Core public definitions matching `Challenge.lean` verbatim |
| [`B2SuperlinearDistinctness/CircuitOps.lean`](./B2SuperlinearDistinctness/CircuitOps.lean) | 302 | Wire widening/shifting, gate extraction (`getGate`), program concatenation (`append`), prefix restriction/lifting (`restrictPrefix`, `liftPrefix`), and multi-output conjunction (`conjOutputs`) |
| [`B2SuperlinearDistinctness/UpperBound.lean`](./B2SuperlinearDistinctness/UpperBound.lean) | 292 | Explicit $\le 4n^2$ `B2Circuit` upper bounds (`elementDistinctness`, `paddedDistinctness`) and non-constancy for all $n \ge 4$ |
| [`B2SuperlinearDistinctness/B2ToNet.lean`](./B2SuperlinearDistinctness/B2ToNet.lean) | 739 | Linear-size compiler from unrestricted single-output `B2Circuit N 1` to trivalent `Diagram F (word N) .unit` (`4 * C.size + 2 * N + 6` vertices), `Net F` realization, and zero-cost `listsFlatEquiv` bridge to `Realizes F w t` |
| [`B2SuperlinearDistinctness/SuperlinearBound.lean`](./B2SuperlinearDistinctness/SuperlinearBound.lean) | 401 | Instantiation of `BatchDescent.manyList_full (ZMod 2)` and proofs of Theorems 1–5 |
| [`OAI/`](./OAI/) | 168,333 (309 files) | Unmodified Apache-2.0 minimal transitive dependency cone of `OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard` from `openai/math` (`0a7d702ba7`) |
| [`comparator.json`](./comparator.json) | — | Comparator configuration listing all 8 headline theorems and permitted axioms |
| [`formalization.yaml`](./formalization.yaml) | — | `formalization.yaml` v0.4 metadata manifest (prepared pending public commit pin) |
| [`PROOF.md`](./PROOF.md) | — | Human-readable end-to-end mathematical proof, compiler construction, and Theorem-to-Lean Concordance |
| [`NOTICE`](./NOTICE) | — | Apache-2.0 attribution notice documenting the unmodified `openai/math` files |
| [`LICENSE`](./LICENSE) | — | Apache License, Version 2.0 |

---

## Building and Verifying

Requirements: Lean 4 `v4.34.1` (automatically selected via [`lean-toolchain`](./lean-toolchain)) and Mathlib4 `d13f23b723b8a846827a245b89c10fc7d3f11612` (pinned in [`lake-manifest.json`](./lake-manifest.json)).

```bash
# 1. Fetch Mathlib4 olean cache (avoids compiling Mathlib from source)
lake exe cache get

# 2. Build Challenge and default targets (B2SuperlinearDistinctness, Solution) with --wfail
lake build Challenge
lake build --wfail B2SuperlinearDistinctness Solution

# 3. Run Audit directly against the freshly built Challenge.olean and Solution.olean
#    (do not rely on a cached `lake build Audit` because dynamic importModules is untracked by Lake)
lake env lean -DwarningAsError=true Audit.lean

# 4. Independent fresh kernel check of the entire Solution environment
lake env leanchecker --fresh Solution
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE) and [`NOTICE`](./NOTICE)).
