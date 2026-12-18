# What did this round rule out?

**Start with `tools/gauge briefing S` or the [board](index.html).** See the [upgrade report](V2_UPGRADE_REPORT.md) for lane coverage and counts. Select 50S for an example. Two better bounds leave the chosen regimes unchanged. A third result eliminates an entire family of countermodels. One verdict for the seam would hide that distinction.

| Rank | Built here | Decision it changes |
|---|---|---|
| **1** | **Frontier diff** · [fixed questions](docket.py), [evidence](evidence.psv), [replay](frontier.py), [board](index.html) | Before launch, choose the precise case that must change. At return, print what newly follows under those same hypotheses. |
| **2** | **Next-lemma check** · [directed implications, counterexamples and stop rules](routes.py) | Before another loop, expose a separation in disguise, replay an obstruction, or name the missing transfer. |

**No global score.** A covered model, a discarded proof method and an avoided citation are three different facts. They cannot be added into a percentage of P ≠ NP. None of these rounds supplies a separation. For any proposed bridge to the main question, show its implication, including every open premise. Otherwise report local value only.

## Run it

From this directory, the [launcher](gauge) pins Python to core 6 and applies the memory and warning settings. No packages or server required. Start with a lane, then inspect an individual question.

```sh
./gauge briefing S                    # targets, three recent seams, every stop and gap
./gauge --through 50 briefing N        # replay an earlier frontier
./gauge briefing all                  # include archived lanes
./gauge hunt ip                       # check an individual target
./gauge hunt ip --via eq              # test a proposed transfer
./gauge hunt ip equality tradeoff     # two tries against one frozen question
./gauge hunt rcp --via pairs          # replay the smallest counterexample
./gauge hunt f2-all                   # check the missing lemma
./gauge show 50S                      # read only the returned deltas
```

Sample output, shortened to the action lines

```text
GAP   · 49I L11 · binary equalities → arbitrary tests, N⁻ᵃ → 1/100, N log log N → 2^Ω(√N).
PIVOT · Charge actual ANDs on both switch orientations. One term can encode Disjointness.
STOP  · Carry a genuine ternary exclusion or prove an affordable guard reduction.
HARD  · 44R L197-203 · f2-all → f2-power → NP ⊄ P/poly → P ≠ NP (one way).
```

## 1 · Frontier diff

**Unit of progress** — a change in the answer to a previously fixed question. Start with a family, model, quantifiers, charged unit, success threshold and allowed inputs. Use exact finite sets when they exist. Otherwise use named cases with explicit inclusion, or an ordered asymptotic bound. The default for incomparable cases is no transfer. A promising unregistered idea gets a new review, never an automatic failure.

### What the replay found

| Historical test | What changed | What survives |
|---|---|---|
| **42I → 48I → 49I → 50I** | 42I L162 already covers 46 nested tables under CQW at the chosen error. 48I L304–308 repeats that coverage and L14 separately adds constant-error rank. 49I L11 gets a superlinear count on the 18 with equality-type binary terms and inverse-polynomial error. 50I L7–12 replaces CQW for the original 46 with spectral-plane and Fourier-rectangle theorems. | **46 → 46**, with an alternative input. The 18 mixed tables still lack this bound for arbitrary tests. No elementary-proof claim. |
| **45S → 46S → 47S → 49S → 50S** | For unrestricted syntactic DAG lines the denominator exponents in n²/logᵇ n run 3, 2, 2, 23/12, 38/21. 46S L14–18 takes depth-two written nodes from n²/log⁵ n to n³/log⁵ n, crossing ω(n²). | More log shaving on lines without crossing the threshold or enabling a separate transfer is **whack-a-mole for this assignment**. The sharper theorem remains recorded. The 48S treewidth restriction cannot fill the unrestricted slot. |
| **49S §4 → 50S §3** | The small designated-sink graph fails at an intermediate target. Short independent key prescriptions plus nonempty wide ancestry for every blocked target force at least (6/5)^⌊B/16⌋ vertices under L105–113. | **Retire** polynomial rewiring of that decoy family. Real proofs can have dependent scores. The graph was never a refutation. |
| **49N → 50N** | The range cap disappears for width-two stored-context DAG Stabbing Planes on the pointer–color family. 50N L7 gives q^Ω(q) with arbitrary coefficients and sharing. | Boolean-semantic width-two DAG R(CP) remains open. A switch to formal sign propagation changes the model. |
| **49F → 50F** | 50F L15–19 gets unrestricted formula trees for a random shared XOR table. L545–564 caps calibrated monotone, homogeneous, vector-subadditive aggregation of the specified coordinates at O(n²/log n). | Retire that measure class for beating this order. Hardwiring the large table still leaves the explicit record open. |
| **44P → 45P → 47P** | At B=√(s log s), u=log log s, v=log log log s, the all-circuit depth window expands from o(Bv) to o(Bu/v). The ratio u/v² diverges. | A logarithmic change **can** open a regime. The longer o(Bu) in 47P needs bounded near degree. Repeatedly weakening the input class would not extend the all-circuit guarantee. |

The board enumerates all 4³ possible triples of two-bit columns. A table is mixed exactly when both 01 and 10 occur. Their count is 64 − 2·27 + 8 = 18. Two of the 46 are constant and cannot achieve error 1/100 since the positive fraction tends to 1/5. The board marks them ×. Each table enters a set once. The same proof split into 46 papers gives the same set. For the S bounds, exact rational pairs (a,b) represent Ω(nᵃ logᵇ n). Lexicographic comparison with (2,0) is strict. B² logᶜ B with B of order n/log n first becomes (2,c−2). Units stay separate.

### Why prose fooled us

- The [periodic table](../../../../periodic_table_of_circuits.html) makes boundaries memorable. Its element 12 still offers 7 or 8, while [Track 13](../../../../HISTORY.md#L84) records 8. Element 34 has a proved badge with conditional inputs. [Open Problems 4–5](../../../../OPEN_PROBLEMS.md#L28) and [the false-lead audit](../../../../HISTORY.md#L655) distinguish the two discharges. A static badge loses both time and assumptions.
- “Solved” can refer to the entire diagonal while the off-diagonal is still live ([problem 6](../../../../OPEN_PROBLEMS.md#L34)). A headline can also suppress the old ceiling. [Tracks 19 and 23](../../../../HISTORY.md#L671) pinned the pure erasure method at 1/2 and changed the method to reach 1.
- An audit verdict addresses soundness. It carries no information about set inclusion. [29C and 30C](../../../../HISTORY.md#L345) even contain rejected arguments alongside surviving pieces. The [recent audit streak](../../../../HISTORY.md#L884) cannot decide where to spend another loop.

## 2 · Next-lemma check

**Run it on the next indispensable lemma.** A directed edge A → B means proving A would prove B. Reachability to a separation merits escalation. Only paths both ways license equivalence. A method stop needs an applicable upper bound, impossibility theorem or witness. A missing transfer is a gap. Unknown means unclassified.

- **A real recursive trap.** In 44R §7 let F=⌈log₂(N+1)⌉. A finite superpolynomial lower bound for a feasible scalar NP family at F−2 NOTs for all large lengths includes N=2ᵐ, where N−2^(F−1)=0. Under NP ⊆ P/poly the report gives polynomial size there. Thus the proposed extension implies NP ⊄ P/poly, hence P ≠ NP since a polynomial-time computation unrolls into polynomial circuits. Density one can omit all powers of two. The existential feasible F−1 version without a polynomial bound has the converse in L207–214. Neither warrants equivalence to P ≠ NP. The proposed extension remains open.
- **Closed methods.** 45Q Theorem 5 supplies polynomial log-depth proofs on abelian mod-3 Tseitin. 46Q L21 gives short proofs even for the indicated ordered A₅ class. 48Q L7 cuts off functional tree PHP evaluations beyond ⌈n/2⌉ for D≥3. This last obstruction gives no general proof upper bound. The 41M §6 oracle obstruction leaves actual verifier syntax available. See also [35D and 36E](../../../../HISTORY.md#L709) on why a log discount misses the clock slack.
- **Executable witnesses.** For 50N L42, t=x∧y forbids 110 while all its pairs occur among 000, 010, 100, 111. For 42I L27, uniform diagonal and off-diagonal mass on a checkerboard have identical marginals and opposite labels. The tool reconstructs both. Neither rules out a method retaining joint information.
- **Conditional caution.** 44R L212 needs largeness, efficient truth-table recognition, usefulness against P/poly and matching pseudorandomness security. The tool does not infer these from “natural.” [Tracks 107–108](../../../../HISTORY.md#L258) similarly distinguish oracle and algebrization limits from outstanding compiler and clock premises.

## Operation and abuse tests

1. **Freeze before launch.** The dispatcher owns the accepted Git revision and goal ID. Record any new inclusion, threshold or method scope in the docket before making it eligible. The historical selection here is retrospective. A different research question can change a PRICE into a crossing.
2. **During a hunt**, send only `goal observation` or `goal --via premise`. Use `./gauge list` for the vocabulary on demand. A proposed change returns REVIEW without writing. After two unchanged observations, pivot to a different witness or end this route. Two is a suggested scheduling budget. A valid new counterexample can go straight to review.
3. **At return**, emit one line such as `50S 101-113 keys excluded`. The independent referee checks the actual quantifiers, units, assumptions, prior coverage and a surviving case. Only the referee admits an entry in [evidence.psv](evidence.psv). Its six fields are seam, inclusive lines, frozen goal, observation, literal source anchor and scoped note. Order by numeric round and then lane. Register new goals and their lane in the docket. Once the audited rows are in history, rebuild with `./gauge render`. The roster, cutoff, archive and totals follow the data. Corrections replace the bad entry in a new reviewed revision and replay its successors. Recheck downstream proofs manually.
4. **Trust boundary.** A hunter could relabel an equality theorem as arbitrary, hide an extra assumption, invent a tiny goal, omit failed tries or edit both tool and data. Run the trusted revision outside the hunter’s write path. Have the dispatcher retain the attempt sequence per assignment and pass it back on each call. Review new scopes and implications independently. The local CLI is stateless and advisory. It cannot enforce dispatcher behavior or prove that a matching quotation entails a claim. No scheduler or proof checker was installed.

## Reproduce

```sh
./gauge verify
./gauge --through 49 hunt ip chain.geometry
./gauge show 48I
./gauge show 50N
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B -m unittest)
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B -O -m unittest)
```

The verifier uses the audited [history](../../../../HISTORY.md#L794) rows from Round 44 onward and checks 41M and 42I as prior evidence. Each claim must match its literal source in the cited Git object and inclusive line range. Verification and regeneration require the local objects. The saved board and short queries work without them. Cutoffs replay earlier evidence against the current questions. A citation check cannot establish the underlying paper proofs.
