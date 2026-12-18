# Gauge v2 · Round 57 audit

**Start with `tools/gauge briefing S`** to see all seven S stops, the open line bound, the covered Frege regimes, three recent citations and the written-node transfer gap. Follow up with `tools/gauge hunt lines --via nodes` or `tools/gauge show 56S` for scope. The [board](index.html) links each milestone to its report.

## What the reports show

At base `e6d5d67`, all 25 audited reports from Rounds 52–56 mention gauge. I searched the original Git blobs resolved from [history](../../../../HISTORY.md#L965) for the word `gauge`, counting each report once. This measures self-reported use. The reports cannot establish elapsed time saved or prove that a lookup prevented duplicate work.

| Round | Reports mentioning gauge | Anchored claims | New stops | New covered models |
|---|---:|---:|---:|---:|
| 52 | 5/5 | 16 | 4 | 2 |
| 53 | 5/5 | 18 | 5 | 2 |
| 54 | 5/5 | 17 | 5 | 1 |
| 55 | 5/5 | 16 | 5 | 2 |
| 56 | 5/5 | 16 | 4 | 1 |
| **Total** | **25/25** | **83** | **23** | **8** |

Two pre-hunt examples show why guessing keys is costly. [56N L302](../../blueprints/seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md#L302) lists five queries covering three of the seven N stops then known. [56S L31](../../blueprints/seam_56s_retractable_frege_lines_and_multidemand_res_mod6/SEAM_REPORT.md#L31) lists four covering two of six S stops. Replaying `--through 55 briefing N` and `--through 55 briefing S` surfaces all seven and six in one call per lane. Relevance still depends on the hypotheses.

## How v2 counts and updates

- **Coverage.** The last numeric seam in [evidence](evidence.psv) sets the query cutoff. Verification independently requires every research row in history from Round 44 onward, skipping Round 51 and meta branches. It checks every literal in the inclusive line range of the unique report at its recorded revision. The 60 audited seams plus 41M and 42I account for the 62 reports and 138 anchors. Verifying a quotation leaves mathematical soundness to the referee.
- **Scope.** The scorecard labels stops and completed models added after Round 51. Including older results, the ledger contains 36 retired methods and 13 complete targets. The board and briefings retain earlier stops. Targets, exclusions and gaps come from the [docket](docket.py). Cutoffs replay evidence against the current questions. Earlier pivot suggestions avoid relying on later results and do not reconstruct old docket versions.
- **Maintenance.** Each of the five updates from `a280bac` through `e6d5d67` changed the same seven gauge files. For an existing observation, append reviewed evidence in round and lane order once the history row exists, then render. Register new observations, targets and wall labels in the docket as needed. Add [milestone captions](briefing.py) for new comparisons when useful. The round archive and inspector include new seams automatically. No counts, cutoff, HTML prose blocks or test totals need hand edits.

## Verification

From this directory on Linux, the launcher pins the CLI to core 6.

```sh
./gauge render && ./gauge verify
taskset -c 6 python3 -W error -B test_gauge.py
taskset -c 6 python3 -W error -B -O test_gauge.py
```

Both commands reported `138 claim anchors · 62 reports · all 60 seams in rounds 44–50 & 52–56`. All 21 tests passed in both modes, including a synthetic three-digit round, omitted evidence, bad locators, lane completeness and deterministic HTML. The largest single briefing was S at 1,326 UTF-8 bytes including its final newline.

Light and dark previews exercised all 62 selections and 10 lane filters at desktop and narrow widths. With the board script removed, native disclosures exposed all 36 stops and 138 claims. The existing server on port 8751 serves the main checkout. This branch supplies its replacement HTML when integrated.
