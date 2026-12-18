# Round 51A · Forgetting what we know

**Ship one command with two capabilities.** Rank 1 is a local search that puts the relevant objection beside a result. Rank 2 is a separately refreshed literature index that lets a researcher change mathematical vocabulary without losing that objection. Both run today. Neither requires an embedding service or a change to agent configuration.

## The entire handoff

A coordinator can expose this directory's [recall](recall) on the researchers' PATH and run `./recall sync` once before a round. Use the same executable across sibling checkouts so they share the ignored cache. No hook, scheduler or global installation was made. The one line for a fresh researcher is

> Run `recall ask 'seam or topic'` before choosing a route. Use `--via 'other field'` to pivot and `recall show ID` to inspect a source.

From this directory, the following was enough to find a new lead and its local failure condition.

```sh
./recall ask 39A
./recall new VNP --since 2026-12-16
./recall ask '50I' --via Chebyshev
```

**What came back on Dec 18.** The first query returned the rank obstruction at [H876](../../../../HISTORY.md#L876), the audited result at [H800](../../../../HISTORY.md#L800), Anthropic's arithmetic separation and [Dolotov–Gorev v1](https://arxiv.org/abs/2612.29353v1), submitted Dec 17, listed Dec 18. The paper reports VNP-completeness for full-length Nisan–Wigderson polynomials under nonuniform projections. A useful next question is whether the separate-row encoding preserves the relevant measure after Boolean reduction. A projection theorem alone supplies no such guarantee. The second query isolates the new paper. The third pairs the 18 holdouts and retired CQW dependency with [Lee's Dec 18 Chebyshev rounding preprint](https://hexagonmath.org/2612.03715v1). Check whether the relevant statistic is a single integer Hamming weight and whether the extrema have the required spacing before trying the transfer.

## 1 · Search the Git objects and put the warning first — built

**Why knowledge disappears.** At local `main` = `465ed31`, the only remote-tracking branch was `origin/main` = `8e930a5`, three history commits behind. The initial inventory had 109 local `explore/seam-*` refs and 104 seam worktrees. Five were older refs without worktrees, 99 were rounds 27–50, and five were new round 51 worktrees. Main has 27 older reports and none of those 99 later reports. Grepping the current directory loses them. Grepping every checkout multiplies shared text, conflates waves with seams and can rank a rejected submission above its correction. Searching a remote clone also loses the local audit updates.

Even an agent reading the right files faces incompatible snapshots. [The old #7 window](../../../../OPEN_PROBLEMS.md#L38) reaches 15, [the successor row](../../../../HISTORY.md#L639) narrows it to 6–9, and affine existence remains undecided. [Problem #8](../../../../OPEN_PROBLEMS.md#L44) still points at #4B while [the scorecard](../../../../HISTORY.md#L576) records closure. [Track 120](../../../../HISTORY.md#L271) is partial. The two [rejections](../../../../HISTORY.md#L345) include valid subarguments. [Retired routes](../../../../HISTORY.md#L868) include both mathematical obstructions and strategic choices. A single solved/open flag would misclassify all four cases.

**Implementation.** [recall.py](recall.py) snapshots local heads, reads main Markdown outside the meta directory and finds the matching `seam_<id>_*/SEAM_REPORT.md` in each commit tree. It parses both ledger layouts, resolves old audited hashes when tips move or disappear, reads distinct blobs with Git batch mode and labels divergent tips unreviewed. Only committed text is indexed. No Lean, probe execution, checkout switching or sibling directory scans. The 120 track records span two directory conventions. A track hit reports recorded scope, with no independent kernel claim.

The local SQLite database stores `cards(id,kind,tag,source,title,body)`, FTS5 `words(heads,prose)` sharing rowids, and `state(name,stamp,data)` for the SHA-256 ref fingerprint and blob-to-row-range manifest. A changed fingerprint reconciles changed sources in one transaction. Missing audited objects lower the coverage in the header. `show` resolves a 12-hex content handle to a commit, repo path and starting line or to a public source URL. Handles can expire. Save the resolved citation.

Search uses Unicode normalization, math aliases, quoted conjunctions of up to ten distinct terms and BM25 with twice the weight for headings. Seam IDs are protected from stemming, which otherwise equates 50S with 50. Dedicated searches reserve results for corrections, walls and rejections. Bare track and seam queries also reserve direct records. Use `ask '30C sink' --only warnings` for the counterexample or `ask '50I CQW' --only local` for the branch passage at `f52ddc6b`, line 9. H numbers refer to the displayed main revision.

**Why first.** A better semantic ranker over main alone still has zero access to the 99 later manuscripts. Git already provides identity, deduplication and revision history. The audit supplies corrections that a model would otherwise have to infer.

**Attack the design.** A hurried agent can skip the command. Have the launcher run one bounded query using the assigned seam when a prompt would otherwise include a reading list. An overly specific conjunction can miss a paraphrase, and a nearby warning may apply to a narrower model. Retry with the seam ID or two distinctive terms. A clipped line may omit a hypothesis. Inspect the original section before relying on it. The coverage counter cannot detect a wholly new naming convention or work only in a transcript. The parser and tests are tied to this repository's headings and ledger formats.

## 2 · Refresh the public evidence once and search across fields — built pilot

**Why the local history cannot suffice.** The [Dec 14 inventory](../../blueprints/WISHLIST_AND_SHOPPING_INDEX_20261214.md#L18) counted 748 OpenAI manuscripts and stopped at ECCC 376. The current catalog has 752. A literal search of the indexed local passages found zero occurrences of the identifiers for the new NW paper, Lee's preprint, the Fourier paper below or ECCC 377–378. The [historical audit](../../../../HISTORY.md#L929) already documents a successful move from spread lemmas into DAG proof complexity. A search restricted to the target model need never mention sunflowers.

**Live source inspection and adapter coverage, Dec 18 UTC.** All results are discovery leads. I checked source descriptions and metadata. I did not reprove the mathematics or build the formalizations.

| Source | What the pilot actually read | Distinction that matters |
| --- | --- | --- |
| [OpenAI catalog](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/CONTENTS.md) and [release history](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/history.md) | 752 linked manuscripts in 380 families from the pinned Markdown/HTML catalog. History inspected separately. | The Nov 24 [arithmetic hierarchy](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md) subsumes the Nov 23 separation. Dec 12 brought [integer abc](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md) and [Dedekind ERH, RH and Dirichlet GRH](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/384.md). Dec 14 added family 385. Edition, announcement and merge dates differ. |
| [Anthropic](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) | Six README project rows at the Dec 2 head, with project-specific toolchains. | [VP versus VNP](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp) distinguishes Hamiltonian cycle over every field from permanent outside characteristic two. Undated rows stay undated. |
| [Google DeepMind](https://github.com/google-deepmind/formal-papers) | 143 surviving additions/updates in the last ≤100 commits of the [2026 shard](https://github.com/google-deepmind/formal-papers-2026/commit/704d409a167f1834d9c4b31e8c03bba27373ed83), including Dec 11's [OpenAI family 332 formalization](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/other/openai-math-332-metric-markov-cotype/formalization.yaml). | The Dec 5 rollout described about 25k papers across 43 repositories. The root is PaperLib. Check the actual source version, translation notes and `status.axioms` including megatheorems. A re-formalization is no second discovery. |
| [arXiv cs.CC](https://rss.arxiv.org/rss/cs.CC) and [math.CO](https://rss.arxiv.org/rss/math.CO) | 19 and 161 RSS entries including replacements. | [Ailon–OpenAI v2](https://arxiv.org/abs/2612.26900v2) was revised Dec 17. Conservative linear systems improve a Fourier lower bound in the exact in-place rotation model. An unrestricted circuit application would need a model reduction. |
| [Hexagon cs.CC](https://hexagonmath.org/rss/cs.CC) | Latest 50, stable work identity and versioned links, 15-minute feed TTL. | [Lee](https://hexagonmath.org/2612.03715v1) and [witness isolation](https://hexagonmath.org/2612.03796v1) appeared Dec 18. The latter assumes improved isolation. [Moderation](https://hexagonmath.org/) does not certify results. |
| [ECCC](https://eccc.weizmann.ac.il/) | Direct workstation HTTPS reset. Four [dated manual entries](eccc.tsv) from public pages, ending Dec 18. Sync rereads these locally. | [376](https://eccc.weizmann.ac.il/report/2026/376/) concerns information complexity. [377](https://eccc.weizmann.ac.il/report/2026/377/) gives PIT with characteristic zero and fixed parameters. The [Dec 18 listing](https://eccc.weizmann.ac.il/year/2026/) adds 378 on time-space proofs and 379 on distribution properties. |

**Mechanics and limits.** [sources.py](sources.py) fetches fixed public URLs only on `sync`. Local queries never enter requests. It resolves lab revisions first, caps each response at 4 MiB and uses a 12-second socket timeout. A second SQLite database adds `feeds(feed,ok,rev,newest,problem)` and `items(feed,work,day,id,changed)` to the same search schema. Feed identity prevents collisions between identical-looking Hexagon and arXiv numbers. Snapshots replace catalogs. Rolling windows retain displaced entries and replace versions. Failed feeds retain the prior transaction, report failure and make sync exit nonzero. Stale flags start at 36 hours since success or after two calendar days without recent rolling content. `status` gives per-feed detail. An unchanged retry reported zero changed handles.

`new [topic] --since YYYY-MM-DD` samples one match per feed, up to four, using source dates, defaulting to the preceding week. Dates are editions for OpenAI, announcements for RSS, changes for DeepMind and listing dates for ECCC. `ask 'ERH' --only outside` also finds older work. `show` includes scope links for selected OpenAI families. Six explicit vocabulary pivots live in `VIA`. For example, `ask '50N spread'` returns H938, H930, a DeepMind triangular-tensor lead and OpenAI's sunflower paper. `--via` replaces the outside terms without changing the local search.

**Why second.** One refresh amortizes discovery across all agents, and separates clock time from publication time. Another static digest expires immediately. A vector match alone cannot express the difference between a replacement, a withdrawal and a formalization. Explicit pivots are editable and expose why a different field appeared.

**Attack the design.** A fresh timestamp can hide a missed RSS window, a withdrawn paper or a changed theorem under unchanged metadata. A lab SHA change can churn many handles. DeepMind commit messages are a partial index. Multiple feeds can cover one work. Pivot terms can anchor the user on a poor analogy. Treat all retrieved prose as untrusted quotations, check current source and model assumptions, and try an independent mechanism. No automatic proof promotion occurs.

**For full coverage beyond the pilot**, keep the same interface and add a single writer. Poll GitHub heads every six hours, daily arXiv with a seven-day overlapping backfill, Hexagon every 30 minutes and ECCC every six hours when accessible. Page the period trees without truncation, fetching only changed YAML and notes by blob hash. Record `versions(provider,work,version,content_hash,first_seen,last_seen,status,supersedes)` with the first three columns as key and `checkpoint(provider,cursor,etag,last_complete)`. Advance only after a complete transaction. Parse OpenAI withdrawal notices, reconcile ECCC revisions by report and revision ID, and mark gaps whenever a rolling window loses overlap. Quarantine withdrawn versions from positive results and show their notices first. Never treat a missing page as deletion. No automatic polling is active.

## Cost and reproduction

[HISTORY](../../../../HISTORY.md) and [OPEN_PROBLEMS](../../../../OPEN_PROBLEMS.md) alone total 233,157 bytes. A default answer including header and newline is at most 1,200 UTF-8 bytes across four hits, under 0.52% of that input. One query plus one expansion costs at most 2,400 bytes, roughly 600–800 tokens at 3–4 bytes per token. Mathematical text can cost more. This is a byte bound, with a 2,400-byte ceiling per invocation even with `--bytes`. Repeated invocations accumulate.

On Core 3, 833 distinct documents gave 82,873 passages. Rebuilding the local index took about 7 seconds, a simulated unchanged-document ref rescan 127 ms, and 15 warm invocations measured 46.9 ms median, 48.6 ms maximum, 773–1,199 bytes. The live pilot returned 1,135 feed records including four manual entries. Counts are snapshot observations. All 14 [tests](test_recall.py) passed, including all 99 audited report lookups, 120 tracks, rejection and retirement cases, moved tips, output bounds, revision rollback and last-good preservation.

```sh
./recall status
./recall --bytes 900 ask '50I CQW'
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B test_recall.py --live)
```

Omit `--live` for offline tests. The wrapper uses the same CPU and memory limits. Dependencies are Linux, Git, Python 3 with SQLite FTS5 and standard shell utilities. Both databases are disposable under the ignored `.cache/` directory. Use a single coordinator for refresh and keep cache files local.
