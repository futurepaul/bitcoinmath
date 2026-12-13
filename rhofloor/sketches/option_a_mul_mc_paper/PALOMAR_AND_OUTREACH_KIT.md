# Palomar and outreach kit for Paul Miller

Prepared 13 December 2026. All messages below are drafts. No public upload, registry submission, issue comment or private message has been made. Replace bracketed links with public, immutable URLs after publication. The local Git repository had no configured remote at the time of inspection.

## 1. Establish a reproducible snapshot

Use the two projects below as separate submissions, in order. The common Git root is `/home/futurepaul/dev/math`. The inspected revision is `f3863292ebafe1c6f2aeed6f841ffc691950370d`. It already separates the other projects into a different repository. Keep that separation.

| Project directory | Challenge lines / bytes | Shared definitions / theorems | Evidence at preparation |
|---|---:|---:|---|
| `mul-mc-all-n` | 296 / 16,569 | 62 / 29 | Audit rerun passed. Prior local NanoDa and con-ron acceptance reported, about 70 seconds for con-ron alone. |
| `apsp-seth-tropical-n3` | 298 / 16,915 | 65 / 12 | Audit rerun passed. Existing local Comparator log records Lean and NanoDa acceptance. |
| `mul-mc-finite-ladder` | 239 / 10,967 | 30 / 15 | Audit rerun passed. Earlier full Comparator acceptance predates cleanup. See §4. |

The fresh audits used copies of `Audit.lean` against existing compiled dependencies. All three and the proposed five-coefficient slice passed the locally available v0.4 metadata schema. These checks leave the cold rebuild and the official workflow to be measured. The 191 tracked files include 161 Lean sources. The longest has 9,191 lines, in `mul-mc-finite-ladder/MulMCFiniteLadder/Mul45/Core.lean`. The snapshot had no symlinks, missing module headers or oversized Lean sources.

### Common checklist for each public pin

- [ ] Review the [submission instructions](https://palomar-registry.org/how-to-submit), [checker contract](https://github.com/PalomarRegistry/PalomarSubmission#required-source-layout), [toolchains](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json) and [profiles](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/execution-profiles.json) on the submission date. Record the checker revision. The inspected minimum was Lean `v4.35.0-rc2`. Both candidates use `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- [ ] Check the entire repository at that SHA. Every regular Lean source must use `module` and have at most 10,000 physical lines, including blanks and comments. The header exception for `lakefile.lean` leaves the line cap in place. Keep symlinks and generated build products out. Confirm one recognized root `LICENSE` matching `Apache-2.0`. The three project copies are byte-identical to the root file. Each selected project should have exactly one Lake configuration and its pinned manifest.
- [ ] Read `Challenge.lean` separately. Check theorem quantifiers, the function computed and what is charged. Keep the statement independent of project implementation imports. Check allowed imports against the current profile. The hard limits are 1,000 lines and 100 KiB. Both statements also fit 300 lines and 32 KiB. Check the two module names and every name in `comparator.json`. Deliberate statement holes are confined to Challenge. The proved dependency chain must exclude `sorryAx`, `Lean.ofReduceBool`, `native_decide` and custom axioms. The allowlist here is `propext`, `Classical.choice` and `Quot.sound`.
- [ ] Review `formalization.yaml` against its schema and the live submission profile. Confirm Paul Miller's authorship and maintainer role, consent, affiliations if supplied, AI assistance, `cs.CC`, MSC 68Q06 and 68Q17, source relationships, exact scope, divergences, `status.main_results` and `alignment.statements`. Keep review status self-assessed until independent review occurs. Cite borrowed constructions individually.
- [ ] Run the local checks below in a clean export. Preserve full logs outside the snapshot. Examine each phase and the audited names and permitted axioms. The local Comparator run is separate from Palomar's mandatory kernel replay.
- [ ] When Paul chooses to publish, make the reviewed commit publicly fetchable on GitHub. Confirm the full SHA from an unauthenticated public commit view. A new commit or standalone extraction needs its own SHA. Recheck the exported tree whenever the SHA changes.
- [ ] Use the [official intake](https://submit.palomar-registry.org/) with the public repository URL, full 40-character commit, project path and truthful submitter relationship. Use the conventional paths inside the selected project by leaving optional overrides blank. Review the displayed files, license, metadata, result list and all preflight diagnostics. An incomplete browser scan is inconclusive. Resolve any errors on a new pin before submitting.
- [ ] For a costly proof, run the [optional predictive workflow](https://github.com/PalomarRegistry/PalomarSubmission#readme) in full mode first. Pin the reusable workflow to the exact checker commit and supply the same commit in its revision input. Save the profile, source pin, data export sizes, kernel outcomes, timing and report. The registry's own run determines its decision.
- [ ] After submission save the receipt, public URL, source SHA, checker revision and final report. Describe successful mechanical verification separately from human assessment. Inspect any advisory warning before quoting a checker result.

### Local commands

Use Bash with Git, tar, elan and the chosen toolchain available. The blocks below operate in a fresh temporary directory. In the same shell run the common block and then the function call for the selected package. Substitute the actual release SHA if it changes.

```bash
set -euo pipefail
repo=/home/futurepaul/dev/math
rev=f3863292ebafe1c6f2aeed6f841ffc691950370d
test "$(git -C "$repo" rev-parse "$rev^{commit}")" = "$rev"
work=$(mktemp -d)
mkdir "$work/tree" "$work/logs"
git -C "$repo" archive "$rev" | tar -xf - -C "$work/tree"
printf 'Logs and export in %s\n' "$work"
timed_phase() {
  local label=$1
  shift
  { time "$@" ; } 2>&1 | tee "$work/logs/$project-$label.log"
}
check_lean_project() (
  set -euo pipefail
  project=$1
  cd "$work/tree/$project"
  export PATH="$(dirname "$(elan which lean)"):$PATH"
  lean --version
  timed_phase cache lake exe cache get
  timed_phase challenge lake build Challenge
  timed_phase proof lake build --wfail "$2" Solution Audit
  timed_phase audit lake env lean Audit.lean
  timed_phase comparator lake comparator
)
```

Build Challenge separately because it contains intentional placeholders. Verify the actual output of `lean --version`, the manifest revision and the final status of each process. A successful `Audit.lean` result requires the exact counts in the table. Preserve the final Comparator output even if the audit passed.

## 2. Priority 1 · unrestricted polynomial multiplication

```bash
check_lean_project mul-mc-all-n MulMCAllN
```

- [ ] Inspect `mul-mc-all-n/Challenge.lean`, especially lines 177–205 and 239–266. In the restriction theorem, $m$ counts pairs of steps. In the coding and depth theorems it counts AND gates. The square-root improvement allows arbitrary intermediate degree. The coding slope requires quadratic wires. The fixed-depth improvement has a depth-dependent coefficient.
- [ ] Check the 29 declarations against `mul-mc-all-n/comparator.json` and `mul-mc-all-n/formalization.yaml`. Give Meshulam credit for the square Hankel theorem. Distinguish the rectangular extension, the construction and the binary counterexample to a proof step. Keep Obuchi's stronger square matrix bound in view.
- [ ] Use project path `mul-mc-all-n`. Confirm the displayed paths above. Check the log for fresh acceptance of the exported Solution, including con-ron or the documented fallback. The earlier 70 seconds cover only one checker.
- [ ] Suggested summary for intake

> We prove in Lean 4 that full multiplication of two binary polynomials of length $n$ requires at least $2n+2m+1$ AND gates whenever $3m^2+17m+8\le n$. Affine operations and reuse of nonlinear wires are free. Separate results address bounded multiplicative depth and quadratic wires. The development used AI assistance.

## 3. Priority 2 · integer min-plus multiplication and reductions

```bash
check_lean_project apsp-seth-tropical-n3 ApspSethTropical
```

- [ ] Use project path `apsp-seth-tropical-n3`. Confirm `apsp-seth-tropical-n3/comparator.json` and `apsp-seth-tropical-n3/formalization.yaml` name the same 12 results. Review the foundational circuit model in `Challenge.lean` through line 61.
- [ ] For positive $n$, the inputs and constants are integers, unary constant shifts are free, and binary addition and minimum gates are counted separately. Fan-out and depth are arbitrary. The square product needs $n^3$ additions and $n^2(n-1)$ minima. The schoolbook circuit attains both. In `ApspSethTropical/CircuitBounds.lean` the proofs start at lines 1171, 1353 and 1610. The middle theorem is internal. Its proof is essential since subtracting two lower bounds would not prove the minimum-gate bound.
- [ ] Credit [Kerr's 1970 thesis](https://ecommons.cornell.edu/entities/publication/4fc7dc54-2092-46ff-9652-7a7422d300da) and [Jerrum–Snir, §4.1, pp. 885–886](https://snir.cs.illinois.edu/listed/J7.pdf#page=12) for the classical background. Section 4.1 gives the iterated scalar product count, specializing to $n^3$ for two matrices. Check the precise Kerr locator and compare models before citing an identical formulation.
- [ ] Check the other ten statements individually. The cubic Boolean bound requires a faithful arithmetic lift. The arbitrary monotone Boolean statement gives $n^2$. The path and triangle results give identities and equivalences. The diameter implication assumes a diameter cost bound and a reduction including a cost inequality. Neither APSP nor SETH is resolved.
- [ ] Suggested summary for intake

> We formalize classical lower bounds for integer min-plus matrix multiplication and related monotone models in Lean 4. For the square min-plus product, $n^3$ addition gates and $2n^3-n^2$ binary gates in total are necessary and sufficient. The package also proves reduction identities and a conditional running-time implication with explicit hypotheses. The development used AI assistance.

## 4. Finite ladder · isolate the five-coefficient result

### Time budget and evidence

The [default execution profile](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/execution-profiles.json) is `palomar-namespace-16x32-v1` on Ubuntu 24.04 AMD64. Its 19,800 seconds give 330 minutes of execution inside a 350-minute job. Use 330 for planning. The [checker implementation notes](https://github.com/PalomarRegistry/PalomarSubmission#readme) cap con-ron at the smaller of 60 minutes and half the remaining budget. A definite rejection blocks acceptance. An inconclusive run hands off to con-leche, capped at 180 minutes subject to the remaining time. NanoDa has a separate 30-minute advisory cap. Recognized resource limits there can produce warnings, while other disagreements still matter. Retain the actual per-kernel reports.

The reported roughly ten-hour run for the full ladder is a warning. Its timing includes a different local verification path. None of the following phase estimates is a measured registry time. The slice reduces 141 Lean files to 32, 201,328 lines to 52,500 and 131,079,219 source bytes to 45,895,025. Scaling 600 minutes by lines or bytes gives 156 or 210 minutes respectively. Neither accounts for the cost of reducing particular proof terms. The estimates below are planning allowances for a clean run with a working dependency cache. They assume successful con-ron replay.

| Phase | Planning minutes | Measurement to retain |
|---|---:|---|
| Preparation, toolchain, dependency cache | 10–20 | Download and preparation logs |
| Statement, core, engines and 20 shards, assembly | 25–65 | Cold build wall time, peak memory, slowest shard |
| Local wrapper and direct audit check | 1–5 | Counts and transitive axiom set |
| Comparator export and primary kernel work | 25–65 | Size of the export, separate replay time if reported |
| con-ron | 10–50 | Decision and remaining budget |
| NanoDa | 5–30 | Outcome and resource notes |
| Report and other overhead | 5–10 | Total elapsed time |
| **Planning range** | **81–245** | **85 minutes left at the upper end** |

The direct audit is included as a local precaution. Avoid double counting prior builds when interpreting phase logs. A con-leche fallback could exhaust the margin. Target a measured full run of at most 250 minutes with a decisive con-ron result on the intended worker. If timing is marginal, inspect the slowest proof replay before further splitting. Separating the upper witness alone retains almost all lower-bound work. Do not infer that the smaller project is safely within budget until it has been timed.

### Exact split

The companion `make_mul5_slice.py` reads the pinned tree with `git show` and creates a new standalone directory. It needs Python 3.10 or later and PyYAML. It refuses an existing destination or one inside the source tree. It verifies the import closure and uses a three-name allowlist. A prefix test on `mul_5_` would also retain the five-by-six results.

1. Preserve `LICENSE`, `.gitignore`, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. Keep the existing library and namespace so every certificate remains byte-identical.
2. Keep exactly the 28 project dependencies below. The twenty shard names are literal and consecutive.

```text
MulMCFiniteLadder/Spec.lean
MulMCFiniteLadder/Foundation/B2Bridge.lean
MulMCFiniteLadder/Mul5/Core.lean
MulMCFiniteLadder/Mul5/ZeroSATBase.lean
MulMCFiniteLadder/Mul5/GenFastBase.lean
MulMCFiniteLadder/Mul5/CleanTier1Engine.lean
MulMCFiniteLadder/Mul5/GenZeroSATEngine.lean
MulMCFiniteLadder/Mul5/Shard0.lean
MulMCFiniteLadder/Mul5/Shard1.lean
MulMCFiniteLadder/Mul5/Shard2.lean
MulMCFiniteLadder/Mul5/Shard3.lean
MulMCFiniteLadder/Mul5/Shard4.lean
MulMCFiniteLadder/Mul5/Shard5.lean
MulMCFiniteLadder/Mul5/Shard6.lean
MulMCFiniteLadder/Mul5/Shard7.lean
MulMCFiniteLadder/Mul5/Shard8.lean
MulMCFiniteLadder/Mul5/Shard9.lean
MulMCFiniteLadder/Mul5/Shard10.lean
MulMCFiniteLadder/Mul5/Shard11.lean
MulMCFiniteLadder/Mul5/Shard12.lean
MulMCFiniteLadder/Mul5/Shard13.lean
MulMCFiniteLadder/Mul5/Shard14.lean
MulMCFiniteLadder/Mul5/Shard15.lean
MulMCFiniteLadder/Mul5/Shard16.lean
MulMCFiniteLadder/Mul5/Shard17.lean
MulMCFiniteLadder/Mul5/Shard18.lean
MulMCFiniteLadder/Mul5/Shard19.lean
MulMCFiniteLadder/Mul5/Floor.lean
```

3. Omit the `Mul45`, `Mul6` and `Mul7` trees, the `Mul56` branch and the rest of `Foundation`. Preserve `sealed_self_m45` in `Mul5/Shard2.lean` at line 1182 and its uses in `Mul5/Floor.lean`. It handles a smaller restriction used by the five-coefficient floor. Keep the 123 clean and 38 general certificates in the shards and the additional clean certificate in the assembly file.
4. Regenerate `MulMCFiniteLadder.lean` with `module` and only `public import MulMCFiniteLadder.Mul5.Floor`. Preserve the 30 shared definitions in `Challenge.lean`. Limit its statements, `Solution.lean`, `Audit.lean`, `comparator.json`, the YAML results and the alignment list to the following three exact names.

```text
MulMCFiniteLadder.mul_5_mc_ge_12
MulMCFiniteLadder.mul_5_b2_nl_ge_12
MulMCFiniteLadder.mul_5_mc_le_13
```

5. Regenerate `formalization.yaml`, `README.md` and `PROOF.md` for this scope. Keep Montgomery's attribution, the AI disclosure, the three allowed axioms and the self-assessed review status. The script produces 41 files including the four Lean entry files and the four metadata and documentation files. It preserves the original Lake package name. For a separate submission use a standalone tree with its own root license and commit.
6. Run the following after the common Bash block. Use a fresh `work` directory for each timing run. If PyYAML is unavailable, install it into a disposable virtual environment first.

```bash
kit=/home/futurepaul/.t3/projects/rhofloor/sketches/option_a_mul_mc_paper
python3 "$kit/make_mul5_slice.py" "$work/tree/mul-mc-five" --repo "$repo"
check_lean_project mul-mc-five MulMCFiniteLadder
```

7. Confirm a 180-line, 7,737-byte Challenge and a 30-definition, three-result audit. For the public standalone submission include **only** the extracted directory contents. Exclude `.lake` and local logs. Leave project path at the repository root. Use the new public SHA and repeat the common intake checks.

**What was tested here.** The extraction ran against the inspected pin. The four new entry files compiled with the retained dependencies already compiled. The resulting direct audit passed with precisely the three permitted axioms. The metadata validated locally. The extraction test did not rebuild or replay the 20 certificate shards from scratch. Running `python3 check_paper.py` beside `paper.md` checks the length-four count, upper tensors, orbit and tail arithmetic. The complete large sealing predicates still rely on the Lean certificates.

## 5. Before circulation

- [ ] In the full ladder, `formalization.yaml` and `PROOF.md` give the compiler an extra `Foundation` namespace component. The actual declarations are `MulMCFiniteLadder.b2Circuit_to_mcCircuit_eval` and `MulMCFiniteLadder.b2Circuit_to_mcCircuit_mcSize` in `MulMCFiniteLadder/Foundation/B2Bridge.lean` at lines 415 and 420. Correct the documentation in a future release and refresh the pin.
- [ ] Keep the audited threshold 69 distinct from the internal threshold 17 and the manuscript's deduction by padding from five. Keep the exact inequality at finite $n$ alongside its asymptotic consequence.
- [ ] I could not substantiate the supplied citation “Cenk–Hasan (2010)”. The records I could verify are [Cenk–Hasan (2015)](https://doi.org/10.1007/s13389-015-0101-6) and [Cenk–Özbudak (2010)](https://doi.org/10.1016/j.jco.2009.11.002). The paper cites both.
- [ ] Link the public source at the exact SHA and the matching manuscript. Credit prior work and invite review of the unrestricted argument. Treat the possible logarithmic consequence of [Obuchi's note](https://github.com/ObuchiYuki/math/blob/main/research/mul5/small-budget/ADDITIVE.md) and [Boyar–Find, Corollary 2](https://arxiv.org/abs/1407.6169) as conditional on the note. Focus on the unconditional square-root improvement. Consider ECCC or arXiv `cs.CC` after mathematical review.

## 6. Private review drafts

### Gregory Morse

**Subject** · A five-coefficient lower bound with unrestricted reuse

Hi Gregory,

Your four-coefficient paper and the notes on the five-coefficient problem helped me understand where nonlinear reuse becomes difficult. With AI assistance I've formalized a lower bound of 12 AND gates for the full five-coefficient product over F₂. Montgomery's construction gives 13. I don't know whether 12 suffice.

Would you be willing to look at the first-exit argument in Sections 2 and 8, particularly the step from a restricted one-slack obstruction back to the original circuit? I'd also appreciate a correction if I've missed an update to the five-coefficient results or described your work inaccurately.

[Manuscript] · [Lean source at commit]

Thanks for considering it,  
Paul Miller

### Yuki Obuchi

**Subject** · Review question about binary polynomial multiplication

Hi Yuki,

With AI assistance I've formalized a restriction argument for full binary polynomial multiplication with free affine operations and unrestricted reuse. It gives at least 2n + 2m + 1 AND gates when n ≥ 3m² + 17m + 8. A separate finite argument leaves the five-coefficient minimum at 12 or 13.

Reading your additive-bound note alongside Boyar–Find's Corollary 2, I thought the two might already give a logarithmically growing excess over 2n. Does the comparison in Section 1 look right to you? If you have time, I'd also welcome scrutiny of the shift accounting in Section 4 or the quadratic versus unrestricted distinction in Section 8.

[Manuscript] · [Lean source at commit]

Many thanks,  
Paul Miller

## 7. CSLib Frontier preparation and comment

- [ ] Recheck [issue 3076](https://github.com/cslib-community/cslib-frontier/issues/3076) and [the current circuit API](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Computability/Circuit/MinPlus/Basic.lean) for work in progress. Offer the lower-bound portion only.
- [ ] The target uses real inputs and constants and rectangular shapes. Specialize it to a positive square size first. Reuse its wire forms, support lemmas and gate costs. Adapt the slope-isolation and minimum-connectivity proofs to real constants, choosing a sufficiently large real test scale for the finitely many intercept differences. Merely restricting inputs to integers leaves arbitrary real constants. A proof handling those constants is still needed.
- [ ] Before a contribution, agree on the target theorem and classical source locator. Read the project's current contributor instructions and Operator's Manual. Plan matching `ComplexityTests/` coverage and a roadmap entry if required. Keep proofs free of placeholders, additional axioms and `native_decide`.

**Comment draft**

> I have a Lean 4 development, prepared with AI assistance, that may help with the Kerr lower-bound item. For positive square size and integer inputs it proves at least $n^3$ binary additions and $n^2(n-1)$ binary minima for min-plus multiplication. Constants and unary shifts are free, and wires can be reused. [Pinned source, CircuitBounds.lean]
>
> I see that the current CSLib definitions use real inputs and constants. The integer proof would need an adaptation, especially where it separates slopes from offsets. Would a first contribution targeting the square case in the existing API be useful? I'd be happy to coordinate on the precise statement and source citation.

## 8. X drafts

Use a public proof link for the five-coefficient result in the first post. The second link should point to the all-length statement at `Challenge.lean` lines 202–205.

**Lead post**

> With AI assistance, I formalized in Lean 4 that multiplying two five-coefficient polynomials over F₂ needs at least 12 AND gates, even with free XORs, constants and unrestricted reuse. A known circuit uses 13. Can 12 suffice?
>
> [Proof link]

**Optional single reply**

> For n coefficients, the same unrestricted model needs at least 2n + 2m + 1 AND gates whenever 3m² + 17m + 8 ≤ n. That gives 2n + (2/√3)√n − O(1). The proof uses alternating restrictions on the two inputs.
>
> [All-n proof link]
