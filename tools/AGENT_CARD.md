# Research agent card · Gen-3 · Round 61+

Run from the repository root. Replace N with F, N, S, W or X.

## Start with the current wall

```sh
tools/cockpit N                       # up to 2400 UTF-8 bytes
tools/cockpit all                     # five-lane dashboard
tools/recall cross N "countermodel"   # other reviewed lanes only
tools/recall cross N STOP             # add a method name to narrow
tools/recall ask '60N P2'
tools/gauge briefing N
tools/gauge hunt rcp --via sp
tools/join intel N                    # incoming USED/PORT, TRY and mismatch warnings
tools/join show 60N.path
tools/join scaffold 60N               # anchored, untyped drafts
```

Read the pinned lines and the referee finding. Name the changed rule, imported premises and first missing obligation. A STOP excludes a specific method. A TRY or an outside citation still needs an independent check.

## Run one controlled experiment

```sh
tools/peel --examples
echo '{"n":2,"calculus":"all"}' | tools/peel lp
PYTHONPATH=tools python3 -c 'from peak import cegis_rational_lp, sqrt_interval; print(sqrt_interval(13,32))'
tools/synth cegis --target 0x6 | tools/synth check
tools/cert example 60n-leaf | tools/cert verify /dev/stdin
tools/margins --examples
tools/spectre --examples
```

* **peel v3** records oracle and learning schedule. Separate binary, ternary_table, ternary_full and ternary_quat. Compare inherited LP vectors, proactive pivots and reexpress separately.
* **peak v3** uses exact CEGIS with violating rows and isqrt enclosures. Recheck ties, endpoints, one-sided limits and every domain condition.
* **synth** keeps three keys for structure, ordered behavior and legal symmetry. Split sample buckets on counterexamples. Count formula occurrences separately from shared DAG gates.
* **cert** bridges exact witnesses to Lean 4. Run `tools/cert emit-lean --out Check.lean witness.json` in a scratch area. Check the theorem, kernel reduction and allowed axioms before citing it.

## Replay before promotion

Make each witness self-binding. Include problem, ordered domain, rules, cost, checker version and actual data. Recompute from scratch. Report the named obligation, failing input, expected and observed values. Mutate one datum and require rejection there. Log coverage and unresolved cases. A budget stop leaves the question open.

```sh
python3 "$probe"
python3 -O "$probe"
tools/mutate "$probe" --seed 61 --limit 8 --check-opt
tools/mutate "$probe" --data-checks   # probes with data_checks()
tools/sync_round draft 60             # optionally --ref-dir DIR
tools/sync_round check                # gauge, path scan and offline suites in both modes
```

Set `probe` to the trusted script first. Archive only SEAM_REPORT.md and its standalone stdlib probe. Inline certificates, use explicit checks in both modes and remove personal paths. Review proposed facets, tally and card signatures before pasting. Drafts never edit the ledgers.
