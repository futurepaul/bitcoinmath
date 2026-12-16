# Track 111 Lean status

The targeted build succeeded on Lean 4.36.0 and the pinned Mathlib. The 22 supporting modules and the master all passed individual strict elaboration with zero warnings. The audit passed in elaboration and executable modes. This track is additive against `11fe92c0def809cda636c21a4d54aecabaedcc9e` (parent `01a19ffc4044864f3a1c5c2473fc8a3f3ce1e76f`).

| Inventory | Count |
|---|---:|
| Library modules including master | 23 |
| Ordered public source theorems below the master | 182 |
| Master theorems | 1 |
| Kernel declarations in those modules | 457 |
| Public and private declarations | 296 and 161 |
| New paths including audit, verifier and three documents | 28 |
| Clean audit controls and rejected audit mutations | 2 and 28 |
| Rejected probe output mutations | 6 |
| Paired byte controls | 19 pairs in both directions |
| Python and Lean fixture variants | 26 and 12 |
| Negative path inventories and import reversals | 8 and 1 |

## Scope

[The brief](TRACK111_BRIEF.md) records the exact theorem signatures. [The proof draft](TRACK111_PROOF_DRAFT.md) explains their mathematical connections. Lean proves the finite inequalities, constructions on the stated data and asymptotic implications. It uses spectral/dependency data, cost envelopes, fixed-label splice semantics, certificate counts, restrictions and incidence data for trimmed DAGs, and machine closure or simulation interfaces. It does not mechanize the random search, compile arbitrary netlists to these interfaces, or implement a theory of oracle Turing machines. The replay independently exercises those interfaces on finite examples. In particular the mixed bound has no hardness conjecture among its hypotheses. The AVOID and Tomar implications retain their separate assumptions. The unrestricted mixed 5n collapse question is open.

The unqualified lower bound 755t/2000 on the minimum of the two triangular exponents is false at t = 1, u = 0. Lean proves the bound on the second term as in the paper, the necessary and sufficient extra condition on u for the minimum, and a counterexample. The fixed rate gives an O(s) lookup bill with small constant. The o(s) total uses the shrinking rate.

### Revision pins and probe clarification

The two relative report links in the frozen Seam 23C report do not resolve at base `11fe92c0`. Both reports are present on `main` and resolve there upon integration. The following pins identify the versions used for this track.

| Seam | Paper revision | Integration revision on main |
|---|---|---|
| 22A | [36810bc](https://github.com/futurepaul/bitcoinmath/blob/36810bcc3ff791da828eeaf4a3894f0b7593167f/rhofloor/sketches/blueprints/seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md) | [Track 108 at 3b12190](https://github.com/futurepaul/bitcoinmath/blob/3b12190343a0d296d578a3efcecde0d046d40133/rhofloor/sketches/frontier_tracks/track108_seam22a_dual_fourier_past_1p185_and_paired_3n/PROOF_DRAFT.md) |
| 22B | [91b79b9](https://github.com/futurepaul/bitcoinmath/blob/91b79b9a7fc393378fa187d0b7212c5652b6fe2f/rhofloor/sketches/blueprints/seam_22b_explicit_short_list_enp_charged_screening/SEAM_REPORT.md) | [Track 107 at 4955aec](https://github.com/futurepaul/bitcoinmath/blob/4955aec8e7e064d1562d019cc6550845e9fadc98/rhofloor/sketches/frontier_tracks/track107_seam22b_explicit_short_list_enp_charged_screening/PROOF_DRAFT.md) |

The comment at `probe_seam23c.py:211` calls the second adaptive sample deterministic. The loop at line 149 retains both hidden coins. On all zeros, `adaptive_graph(12, 6, 0)` has **two** accepting boundary paths after parallel labels are collapsed. The independent fixed-coin replay has one and checks uniqueness on every accepted word. Both variants choose locations adaptively. Both frozen inputs are unchanged.

## Reproduction

Run from the `rhofloor` directory in the target checkout. The required scope, CPU and thread settings apply to every command below, including the child probe and temporary Lean controls. The systemd scope announcement belongs to the wrapper. The captured verifier stderr streams were empty.

```bash
track111_run() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "$@"
}
track111_dir=sketches/frontier_tracks/track111_seam23c_adaptive_covers_affine_mixing_bridge_and_oracles
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
track111_run lake build RhoFloor.Frontier.Track111
for module in RhoFloor/Frontier/Track111*.lean
do
  track111_run lake env lean "${strict[@]}" "$module" || exit 1
done
track111_run lake env lean "${strict[@]}" "$track111_dir/Audit.lean"
track111_run lake env lean "${strict[@]}" --run "$track111_dir/Audit.lean"
track111_run python3 -W error -B "$track111_dir/verify_track111.py" --audit-controls
track111_run python3 -W error -B "$track111_dir/verify_track111.py"
track111_run python3 -W error -B "$track111_dir/verify_track111.py"
```

Both SHA-256 pins match the immutable inputs.

```text
2dd782b5ed01e1a124f2b8539d670d552952743a58760ff3a94c490aa30a17b8  sketches/blueprints/seam_23c_escaping_ordered_covers_and_5n_oracles/SEAM_REPORT.md
355dc8c3e8e54be121e570852b7ec77fb5a83d7e5e2be736a4de0a80604bd347  sketches/blueprints/seam_23c_escaping_ordered_covers_and_5n_oracles/probe_seam23c.py
```

### Kernel audit

The first closure covers all declarations, including private and generated constants, and the second starts at the master alone. Each traversal follows types, definitions, proofs, opaque bodies, constructors and recursor rules, rejecting any other assumption. Public source theorem names come from declaration ranges, with the master removed. The audit walks the proof tree left to right and requires direct constants, exact kernel types and definitional equality, the ordered name and proof hash, and the hash of the complete kernel type representation. The printed signature ledger is independently rendered during elaboration. The fresh executable import repeats the kernel checks and ledger hashes. This avoids dependence on pretty-printer extensions in the fresh environment.

An in-file Lean guard cannot execute after an earlier `#exit`. Lean can exit successfully without running the audit. Acceptance therefore requires `--audit-controls` to verify both the source and the transcript externally. The exact bytes of `Audit.lean` must match its SHA-256 pin, with no forbidden Lean substrings and no raw `#exit`. Lean must exit zero with empty stderr. Its stdout must match the following four-line block byte for byte, including the final newline, once in strict elaboration and twice in `--run` mode. The second block comes from the private-level reimport.

```text
PASS 23 modules, 457 declarations (161 private)
PASS 182 ordered signatures, kernel types, body hashes and direct proofs
Closure 27406 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 27375 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

The first command after the imports and namespace opening scans the full source for `#exit`. The last command reparses `main`, checks adjacency, parses the remaining command body as a single term, checks actual EOF and verifies the preceding source digest. The audit allows only definitions and theorems among local declarations. Both modes rejected a local assumption outside the track namespace even in a separate copy with its preamble digest recomputed.

The controls run in an isolated temporary directory. Both modes accepted the untouched file and rejected all fourteen mutations. For the first twelve, Lean also exited nonzero with the expected diagnostic. The last two produced zero audit blocks. Lean 4.36.0 printed only its `using 'exit' to interrupt Lean` warning on stdout. Both strict runs and the executable with a replacement `main` exited zero. Without a `main`, `--run` exited 1 and reported the missing declaration on stderr. The negative controls allow only empty stdout or that exact warning with its source location. The acceptance check compares the unmodified stdout. All four cases independently failed the source checks and the transcript comparison.

* Remove a component pin.
* Change the full kernel type pin.
* Change the proof hash.
* Insert a theorem between `main` and the final guard.
* Insert `#check Nat` between `main` and the final guard.
* Add an assumption inside the track namespace before `main`.
* Add an assumption outside the track namespace before `main`.
* Insert an assumption, disable warnings as errors and issue `#exit` before `main`.
* Insert the same sequence before the final guard.
* Append a theorem after the final guard.
* Append `#check Nat` after the final guard.
* Append an assumption after the final guard.
* Insert `axiom stray : False`, `set_option warningAsError false` and `#exit` immediately before the first `run_cmd do` guard on line 7 (`exit-before-guard`).
* Repeat that insertion with `def main : IO Unit := pure ()` between the assumption and the option (`exit-before-guard-main`).

### Source and finite controls

The Python verifier uses directory-qualified POSIX paths. It pins the master header in the intended order, the base Frontier path inventory, each new source and document, and its own bytes with only its single digest field zeroed. Other independently numbered tracks with their own master may coexist after integration. The existing path inventory digest was also checked against main after excluding later tracks. Extra files, swapped paths and duplicate names within the track fail. These are drift checks, not authentication against an attacker who rewrites the checker and all pins.

There is no heuristic reachability classifier. The byte contract rejects changes independently of execution. Closed Python fixtures execute both variants of constant folding, literal and named ranges, decorators that replace targets or write globals, chained comparisons, captures, wrappers, computed aliases, global/nonlocal resets, singleton iteration and comprehensions. Lean fixtures use actual elaborated expressions for multiline binders, nested let/have, references in statements, and evaluation for if/match. Those controls make no claim to decide arbitrary source reachability. The finite verifier runs the frozen probe in a child process with the additional address-space and niceness constraints, then uses its own implementations and seed 1112303. The frozen probe uses seed 2303, hence the differing random merger counts.

The frozen probe’s raw stdout has SHA-256 `64563f4c89d4f3572d269536983b8c023979173ab0898c80cc9c2057b2e1a048`. The verifier also parses two complete lines and requires exactly 112 words, 45298 adverse splits, 3900 random mixed DAGs and 2518 mergers. The count checks reject a fabricated summary and four individual count corruptions. An extra line before PASS leaves the counts intact and fails the digest check.

### Verbatim verifier stdout

The `--audit-controls` run exited zero with empty stderr and printed the following two lines.

```text
Integrity | 28 additions, 2 frozen inputs, 23 library modules, exact import order
Audit | 2 live positives and 28 rejected mutations
```

Two consecutive runs without arguments exited zero with empty stderr and identical stdout. The following is the full common stream.

```text
Integrity | 28 additions, 2 frozen inputs, 23 library modules, exact import order
Controls | 19 paired byte mutations, 38 accepts and 38 rejects, 26 Python executions
Stage 1 | unmodified probe PASS, pinned CPU, nice >= 10, 1 GiB address limit
Projections | 128 words, 696 flat marginals, 36 dependent quadruples
Field | 65536 seeds, maximum bias 7/256, maximum pair atom 137/512
Paths | 30 adaptive graphs, all-zero boundary paths 2 vs 1, 42 completed words
Hashes | 100 one- and two-map obstructions, K = 16, 32, 64, 128
History | 8192 reconstructions, rare ranks exercised, savings >= M/32
Separation | 8388608 bits, polar rank 22, tight block rank 4, 11775 < 81920
Scales | 6 gate ledgers, 12 singleton and sparse budgets, 6 strict gaps
Lookups | 84 packet and column expansions, 1900 raw payloads
Library | 4 persistent XOR chains, 16384 local replays
Singleton | 576 prefix counts, 256 adaptive sparse prescriptions
Comparator | 65536 codes, 112 words, 60200 zero preimages, hole 1, degrees [5, 11, 13, 14]
Counting | 45298 additive splits, relative/tail and strict chunk checks, triangular correction
Reverse | 8191 screens, 65536 doubling and 65536 stretch cases, padded generator
Storage | 4096 oracle pairs with and without complements, 12 endpoint bills
Forcing | 160 adaptive decisions, 2672 completions
Restriction | 133320 signed programs, 1024 unary compositions over 16 operations
Mixed | 3900 DAGs, 2503 mergers, 528 nonempty qualifying DAGs, 4 menu and allocation checks
Recursion | 500 suffix reconstructions, 10 width checks, 30 fixed-depth checks
PASS Track 111
```
