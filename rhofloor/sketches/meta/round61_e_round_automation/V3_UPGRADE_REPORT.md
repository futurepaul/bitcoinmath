# Meta 61E · Round automation

## Use

Run from the repository root.

```sh
tools/cockpit N
tools/cockpit all --bytes 1800
tools/recall cross N countermodel
tools/recall cross S STOP planar_log
tools/sync_round draft 60
tools/sync_round check
```

The lane brief runs gauge, recall and join concurrently. It keeps incoming USED, PORT and TRY rows and falls back to bridges if intel is unavailable. A failed validation stays visible. The cap includes the final newline and respects UTF-8 code points. The executive dashboard uses one gauge snapshot and one `recall lane all` snapshot. Open an individual lane for live transfers and runnable commands.

`recall cross` filters reviewed source tags by donor before each search limit. Without a topic it shows the latest audit headline and a gauge STOP from each other lane. A method name narrows STOP results. `recall ledger R` exports the matching main branch names, revision prefixes and commit-matched audits as JSON for the draft command. It bypasses the search caches.

The offline bibliography now includes [Li on multiplicative codes](https://arxiv.org/abs/2612.16305v1) and [Doron-Arad and Mossel on three-body prediction](https://arxiv.org/abs/2612.22767v1). These are leads. The authors report Lean verification of the latter result.

## Draft contract

`sync_round draft R` requires a committed report and matching probe in each seam folder. It rejects extra files, symlinks, personal paths, ambiguous branches and byte differences from the pinned Git objects. Archived history pins take precedence. For a fresh seam it uses the matching local branch or the most recent non-merge path commit, labeling a branch name inferred from the directory. It checks every evidence and card literal on its stated lines of the report from `git show` before printing any block.

For fresh work the first summary list supplies candidate headlines and evidence. Existing rounds retain recorded gauge facets and use `join scaffold`. Review new goal and facet names and replace the unknown card signature before promotion. A missing review leaves a PENDING draft with the TSV row commented out. No ledger is edited.

Use `--ref-dir DIR` with names such as `ref_seam60f.md`. A supplied review overrides that seam's archived review. Include a verdict, a four-count tally and explicitly labeled findings or numbered lists under P2 and P3 headings. For example,

```text
Verdict: SOUND WITH MINOR FIXES
Commit: 09032f8
P0/P1/P2/P3: 0/0/1/1
- P2 P10 Add a failing control.
- P3 M20 Name the domain.
```

The example is synthetic. A commit mismatch, duplicate file or inconsistent P2/P3 count aborts the draft. Optional Headline, Wall and Probe notes fields override generated text.

## Local verification

- Round 60 replay covered F, N, S, W and X. The independent test reread all five full SHAs and verified 16 evidence anchors and 15 scaffold anchors. With the published rows withheld, all 15 newly extracted bullet ranges also supplied valid evidence and card literals.
- On core 7 all 13 automation tests passed in normal and optimized Python. On core 3 all 25 offline recall tests passed in both modes. The separate live network test stayed disabled.
- Three runs per target on core 7 produced 1,851–2,215 bytes per lane and 2,399 bytes for all. The dashboard took 85 ms. Individual lanes took 329–337 ms, over the 250 ms target. The read-only `join intel N` subprocess alone took 294 ms. No stale transfer cache or skipped verification was used.
- `sync_round check` runs `gauge verify`, scans tools, meta and audited seam directories from Round 27 onward with `git grep --untracked`, then runs the discovered offline suites and the standalone discovery probe in both modes. The path scan and all 189 gauge anchors passed. Two gauge tests failed in both modes. The archived board lacks 14 receipts now supplied by join, so `test_bridge_receipts` and `test_archived_sources_and_render` disagree with the saved HTML. The check returns a failure until that board is refreshed. The other suites passed.

