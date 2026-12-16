# Track 102 verification record

The local branch is `explore/seam-20a-asymmetric-pcp-and-nonaffine-3n-influence`.
Stage 1 base is `6df100754518c0e85bc8642e909b0c7bde90bda5`.
The library adds 27 modules in `RhoFloor/Frontier`, including the umbrella.
No existing source, default import list or Lake configuration changed.
The capstone `RhoFloor.Track102.track102_master_capstone` has 191 direct
components. The kernel inventory has 432 distinct names.

## Provenance

The following frozen inputs are relative to
`rhofloor/sketches/blueprints/seam_20a_asymmetric_pcp_and_nonaffine_3n/`.

| File | SHA-256 |
| --- | --- |
| `SEAM_REPORT.md` | `50023735bdf56fb3e88d2ebe8769288ae0d30e1e1c50368caa745900997612ae` |
| `probe_seam20a.py` | `55775462df4e1875b2f6ff44583c71baee1b46cac3df4efa947c5a73036ffc63` |

The verifier hashes both inputs as bytes, independently replays finite
instances, and pins the full contents of every library module, `Audit.lean`
and all three Markdown records, including this one. The script itself is
the local manifest and is subject to its own AST reachability and hygiene
checks. It uses only the Python standard library. Its negative controls
include a one-byte modification of each pinned file.

[BRIEF.md](BRIEF.md) contains the exact printed statements.
[PROOF_DRAFT.md](PROOF_DRAFT.md) records the P2 padding schedule and both
P3 clarifications, including the bit-tag bill and Track 88 / 15B connection.
The machine hierarchy, PCP compilation, eventual sampler success, conditional
short-seed result, and security-preserving reductions are explicit interfaces.
The \(3/2\) circuit lower bound and bounded-rank terminal-table obstruction
are finite results. The elementary small-bias argument uses a logarithmic
degree with fixed coefficient below one in base two.

## Reproduction

Run the following shell commands from `rhofloor`. Each invocation has its
own user scope with CPU affinity 3, one Lean thread, an 8 GiB memory ceiling
and zero swap. The toolchain was Lean 4.36.0 (commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and CPython 3.14.10.
The target build was repeated with a warm cache. The strict loop checked
each of the 27 library sources individually.

```bash
set -e
function scoped102() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 "$@"
}
t=sketches/frontier_tracks/track102_seam20a_quad_lookup_direct_mean_and_crypto
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
scoped102 lake build RhoFloor.Frontier.Track102
for file in RhoFloor/Frontier/Track102*.lean; do
  scoped102 lake env lean "${strict[@]}" "$file"
done
scoped102 lake env lean "${strict[@]}" "$t/Audit.lean"
scoped102 lake env lean "${strict[@]}" --run "$t/Audit.lean"
scoped102 lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track102*.lean
scoped102 python3 -W error -B "$t/verify_track102.py"
```

## Checks and isolated mutations

Elaboration checks the ordinary printer byte for byte against the signature
block, checks the fully explicit printer hash and hashes the constructor
representation of each kernel type. Each proof leaf must be a distinct direct
constant with the required type under definitional equality. Each module's
public and private inventory is checked, including generated declarations.
The traversal follows types and bodies, checks reachable definitions and
opaque declarations from the capstone and separately from `main`, and checks
foundation dependencies of every library declaration. The final command
reparses the source after `main` and checks end of input. The runtime pass
imports private bodies in a fresh environment and repeats the kernel checks.
This accounts for the repeated output below.

The Python source analyses track bindings and control flow for the tested
language constructs. They complement the Lean kernel and full-file digests.
They do not establish semantic reachability for arbitrary metaprograms,
reflection or dynamic Python code. The 174,251 spans are two-dimensional
subspaces of the ten-dimensional space of four-bit quadratics modulo
constants. The adaptive replay uses a fixed seed and tests the dimension
threshold with 192 instances.

The isolated tests used copies under `/tmp/track102_scratch`. The two type
mutations recompiled both the chart module and the umbrella before auditing.
They changed the first real parameter of `chart_round` to a natural with
coercions and inserted an extra false premise respectively. A third library
variant added an unused private opaque declaration. Separate audit copies
introduced an unused private opaque declaration before `main` or a trailing
evaluation after the guard. The two scanner tests supplied an unused Lean
declaration and a Python function referenced only under a false guard.
Success required rejection for the expected reason, including when the
digest check was bypassed to exercise the scanners directly.

## Captured standard output

Each fenced block below contains the original standard output of that check,
including the empty strict loop. The transient unit identifiers issued by
the scope launcher went to standard error.

### Target build

```text
Build completed successfully (6551 jobs).
```

### Strict elaboration of all library sources

```text
```

### Strict elaboration of the audit

```text
PASS 191 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 191/191
PASS 34 kernel definitions reachable from main
PASS 191 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track102 1 0 1 1 0 1 0
RhoFloor.Frontier.Track102Adaptive 15 10 25 13 0 14 10
RhoFloor.Frontier.Track102Assembly 10 3 13 10 0 10 3
RhoFloor.Frontier.Track102Bank 7 5 12 7 0 7 5
RhoFloor.Frontier.Track102Bridge 9 2 11 9 0 9 2
RhoFloor.Frontier.Track102Capacity 6 7 13 5 0 5 7
RhoFloor.Frontier.Track102Charts 7 7 14 5 0 6 7
RhoFloor.Frontier.Track102Circuit 8 6 14 4 0 5 6
RhoFloor.Frontier.Track102Contract 18 9 27 10 0 14 9
RhoFloor.Frontier.Track102Crypto 11 2 13 9 0 10 2
RhoFloor.Frontier.Track102Degree 19 3 22 11 0 14 3
RhoFloor.Frontier.Track102Errors 6 8 14 3 0 4 8
RhoFloor.Frontier.Track102Examples 6 3 9 6 0 6 3
RhoFloor.Frontier.Track102Extractor 13 11 24 8 0 11 11
RhoFloor.Frontier.Track102Five 11 6 17 5 1 7 6
RhoFloor.Frontier.Track102Fourier 13 6 19 11 0 12 6
RhoFloor.Frontier.Track102Growth 14 11 25 10 0 11 11
RhoFloor.Frontier.Track102Means 9 1 10 9 0 9 1
RhoFloor.Frontier.Track102Power 3 1 4 3 0 3 1
RhoFloor.Frontier.Track102Price 7 6 13 4 0 4 6
RhoFloor.Frontier.Track102Products 9 9 18 7 0 8 9
RhoFloor.Frontier.Track102Readout 10 6 16 10 0 10 6
RhoFloor.Frontier.Track102Sampling 14 1 15 7 0 11 1
RhoFloor.Frontier.Track102Shortcuts 19 4 23 7 0 12 4
RhoFloor.Frontier.Track102Walsh 15 7 22 8 0 11 7
RhoFloor.Frontier.Track102Wedge 11 10 21 4 2 10 10
RhoFloor.Frontier.Track102Xor 9 8 17 6 0 8 8
PASS 27 modules 432 entries 280 public 152 private, 432 distinct kernel names
PASS 191 source components + 1 capstone, 3 private source theorems, 40 public helpers
PASS direct proof constants and isDefEq 191/191
PASS 48 kernel definitions reachable from RhoFloor.Track102.track102_master_capstone
Closure 32025 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Strict elaboration and execution of the audit

```text
PASS 191 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 191/191
PASS 34 kernel definitions reachable from main
PASS 191 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track102 1 0 1 1 0 1 0
RhoFloor.Frontier.Track102Adaptive 15 10 25 13 0 14 10
RhoFloor.Frontier.Track102Assembly 10 3 13 10 0 10 3
RhoFloor.Frontier.Track102Bank 7 5 12 7 0 7 5
RhoFloor.Frontier.Track102Bridge 9 2 11 9 0 9 2
RhoFloor.Frontier.Track102Capacity 6 7 13 5 0 5 7
RhoFloor.Frontier.Track102Charts 7 7 14 5 0 6 7
RhoFloor.Frontier.Track102Circuit 8 6 14 4 0 5 6
RhoFloor.Frontier.Track102Contract 18 9 27 10 0 14 9
RhoFloor.Frontier.Track102Crypto 11 2 13 9 0 10 2
RhoFloor.Frontier.Track102Degree 19 3 22 11 0 14 3
RhoFloor.Frontier.Track102Errors 6 8 14 3 0 4 8
RhoFloor.Frontier.Track102Examples 6 3 9 6 0 6 3
RhoFloor.Frontier.Track102Extractor 13 11 24 8 0 11 11
RhoFloor.Frontier.Track102Five 11 6 17 5 1 7 6
RhoFloor.Frontier.Track102Fourier 13 6 19 11 0 12 6
RhoFloor.Frontier.Track102Growth 14 11 25 10 0 11 11
RhoFloor.Frontier.Track102Means 9 1 10 9 0 9 1
RhoFloor.Frontier.Track102Power 3 1 4 3 0 3 1
RhoFloor.Frontier.Track102Price 7 6 13 4 0 4 6
RhoFloor.Frontier.Track102Products 9 9 18 7 0 8 9
RhoFloor.Frontier.Track102Readout 10 6 16 10 0 10 6
RhoFloor.Frontier.Track102Sampling 14 1 15 7 0 11 1
RhoFloor.Frontier.Track102Shortcuts 19 4 23 7 0 12 4
RhoFloor.Frontier.Track102Walsh 15 7 22 8 0 11 7
RhoFloor.Frontier.Track102Wedge 11 10 21 4 2 10 10
RhoFloor.Frontier.Track102Xor 9 8 17 6 0 8 8
PASS 27 modules 432 entries 280 public 152 private, 432 distinct kernel names
PASS 191 source components + 1 capstone, 3 private source theorems, 40 public helpers
PASS direct proof constants and isDefEq 191/191
PASS 48 kernel definitions reachable from RhoFloor.Track102.track102_master_capstone
Closure 32025 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 191 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track102 1 0 1 1 0 1 0
RhoFloor.Frontier.Track102Adaptive 15 10 25 13 0 14 10
RhoFloor.Frontier.Track102Assembly 10 3 13 10 0 10 3
RhoFloor.Frontier.Track102Bank 7 5 12 7 0 7 5
RhoFloor.Frontier.Track102Bridge 9 2 11 9 0 9 2
RhoFloor.Frontier.Track102Capacity 6 7 13 5 0 5 7
RhoFloor.Frontier.Track102Charts 7 7 14 5 0 6 7
RhoFloor.Frontier.Track102Circuit 8 6 14 4 0 5 6
RhoFloor.Frontier.Track102Contract 18 9 27 10 0 14 9
RhoFloor.Frontier.Track102Crypto 11 2 13 9 0 10 2
RhoFloor.Frontier.Track102Degree 19 3 22 11 0 14 3
RhoFloor.Frontier.Track102Errors 6 8 14 3 0 4 8
RhoFloor.Frontier.Track102Examples 6 3 9 6 0 6 3
RhoFloor.Frontier.Track102Extractor 13 11 24 8 0 11 11
RhoFloor.Frontier.Track102Five 11 6 17 5 1 7 6
RhoFloor.Frontier.Track102Fourier 13 6 19 11 0 12 6
RhoFloor.Frontier.Track102Growth 14 11 25 10 0 11 11
RhoFloor.Frontier.Track102Means 9 1 10 9 0 9 1
RhoFloor.Frontier.Track102Power 3 1 4 3 0 3 1
RhoFloor.Frontier.Track102Price 7 6 13 4 0 4 6
RhoFloor.Frontier.Track102Products 9 9 18 7 0 8 9
RhoFloor.Frontier.Track102Readout 10 6 16 10 0 10 6
RhoFloor.Frontier.Track102Sampling 14 1 15 7 0 11 1
RhoFloor.Frontier.Track102Shortcuts 19 4 23 7 0 12 4
RhoFloor.Frontier.Track102Walsh 15 7 22 8 0 11 7
RhoFloor.Frontier.Track102Wedge 11 10 21 4 2 10 10
RhoFloor.Frontier.Track102Xor 9 8 17 6 0 8 8
PASS 27 modules 432 entries 280 public 152 private, 432 distinct kernel names
PASS 191 source components + 1 capstone, 3 private source theorems, 40 public helpers
PASS direct proof constants and isDefEq 191/191
PASS 48 kernel definitions reachable from RhoFloor.Track102.track102_master_capstone
Closure 32025 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Repository assumptions check

```text
RhoFloor.Frontier.Track102: 1 decls checked, bad=0
RhoFloor.Frontier.Track102Adaptive: 25 decls checked, bad=0
RhoFloor.Frontier.Track102Assembly: 13 decls checked, bad=0
RhoFloor.Frontier.Track102Bank: 12 decls checked, bad=0
RhoFloor.Frontier.Track102Bridge: 11 decls checked, bad=0
RhoFloor.Frontier.Track102Capacity: 13 decls checked, bad=0
RhoFloor.Frontier.Track102Charts: 14 decls checked, bad=0
RhoFloor.Frontier.Track102Circuit: 14 decls checked, bad=0
RhoFloor.Frontier.Track102Contract: 27 decls checked, bad=0
RhoFloor.Frontier.Track102Crypto: 13 decls checked, bad=0
RhoFloor.Frontier.Track102Degree: 22 decls checked, bad=0
RhoFloor.Frontier.Track102Errors: 14 decls checked, bad=0
RhoFloor.Frontier.Track102Examples: 9 decls checked, bad=0
RhoFloor.Frontier.Track102Extractor: 24 decls checked, bad=0
RhoFloor.Frontier.Track102Five: 17 decls checked, bad=0
RhoFloor.Frontier.Track102Fourier: 19 decls checked, bad=0
RhoFloor.Frontier.Track102Growth: 25 decls checked, bad=0
RhoFloor.Frontier.Track102Means: 10 decls checked, bad=0
RhoFloor.Frontier.Track102Power: 4 decls checked, bad=0
RhoFloor.Frontier.Track102Price: 13 decls checked, bad=0
RhoFloor.Frontier.Track102Products: 18 decls checked, bad=0
RhoFloor.Frontier.Track102Readout: 16 decls checked, bad=0
RhoFloor.Frontier.Track102Sampling: 15 decls checked, bad=0
RhoFloor.Frontier.Track102Shortcuts: 23 decls checked, bad=0
RhoFloor.Frontier.Track102Walsh: 22 decls checked, bad=0
RhoFloor.Frontier.Track102Wedge: 21 decls checked, bad=0
RhoFloor.Frontier.Track102Xor: 17 decls checked, bad=0
TOTAL: 27 modules, 432 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### Isolated mutation harness

```text
REJECT coercion - Explicit kernel type mismatch at RhoFloor.Track102.chart_round
REJECT premise - Explicit kernel type mismatch at RhoFloor.Track102.chart_round
REJECT privateOpaque - Module inventory changed at RhoFloor.Frontier.Track102Charts
REJECT auditOpaque - Unreachable definition
REJECT afterMain - Expected a single final body
REJECT LeanScanner - unused declarations ['orphan']
REJECT PythonScanner - unused Python function ['orphan']
```

### Independent verifier

```text
PASS CPU 3, 2 frozen inputs, 31 sealed files
PASS 191 direct components, 59 non-entry definitions and Python function reachability
PASS 581 negative controls and live counterparts
PASS five live inputs, two products, 65536 quadratics, both colour ideals
PASS all 174251 rank-two four-bit spans, sizes 4/8/16 in 14336/150640/9275 cases
PASS 192 adaptive cells at the exact threshold
PASS seven modular spectra, five bent spectra, conditioned biases and 512 cubic direction triples
PASS seven independent P5 pairs and 3968 conditioned shear means
```
