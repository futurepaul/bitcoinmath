# SHRINCS scheduling with two shared keys

Six signing jobs need a budget of **four** saved fallbacks if retry sizes are fixed.
Resizing the retry cuts the budget to **three**. Allowing fallback before a key runs
out of slots cuts it to **two**, even with a fixed batch size.

For every positive integer `k`, key A has `2k` jobs and `3k` stateful slots.
Key B has `4k` jobs and `5k` slots. Allow at most two successful saves, including
the final save, and at most two crashes. Each row gives the smallest count limit
that a single policy can meet on every run.

| When fallback is allowed | Batch sizes | Limit | Theorem |
|---|---|---:|---|
| Only after exhaustion on that key | Fixed in advance | ⌈16k/5⌉ | `exact_fixed` |
| Only after exhaustion on that key | May change on retry | 3k | `exact_resize` |
| Before exhaustion too | Always 3k, or unrestricted | 2k | `two_saves` |

## Scheduling rules

Jobs on a key share one balance. Spending a slot on one job can leave fewer
slots for another. The jobs, messages, indexes and assigned keys stay fixed.
The scheduler can reorder pending jobs and change batch membership on retry.
There is no separate limit on batch size.

1. Choose a nonempty batch before the outcome. Each selected job uses either
   one slot on its key or a stateless fallback. Under exhaustion, offer as many
   slots as possible on each key. Under early fallback, choose the modes before
   the outcome and allow new choices on retry.
2. An atomic save retains all selected results, spends the offered slots and
   removes the selected jobs. Only retained fallbacks count.
3. A crash discards all results of that attempt. On each key independently,
   any number of offered slots from zero to all can be lost. The scheduler
   sees both losses. Lost slots never return. No other work uses the balances.
   Every attempt eventually ends in a save or a crash.

With fixed sizes, the first batch and its retries have the same total size.
After one save, all remaining jobs must go in the final batch. A first batch
that contains every job needs just one save. In the early fallback model,
`Can (some w)` imposes width `w` on **every** attempt. The lower bound holds
even for `Can none`, which allows any width.

## Check the count bounds

For six jobs (`k = 1`), use batches of one A job and two B jobs for the
fixed-size bound. With resizing, start with three B jobs and retry with one
job from each key after a crash. The table shows saved fallbacks as pairs
`(A, B)` when each crash loses every offered slot.

| Crashes | Fixed | Resizable |
|---|---:|---:|
| Both after the first save | (1, 2) | (2, 1) |
| One before each save | (1, 2) | (0, 3) |
| Both before the first save | (1, 3) | (0, 3) |

For example, two early crashes under the fixed policy leave one slot per key
for two A jobs and four B jobs. Under the resizable policy they leave two A
slots and one B slot. That extra A slot accounts for the difference.

For general `k`, scale the resizable policy by `k`. For fixed sizes and
`k ≥ 2`, set `h = ⌈16k/5⌉`. Start with `(5k − h, 4k − h)` and retry with
`(0, 9k − 2h)`. At `k = 5`, this changes `(9, 4)` to `(0, 13)` and guarantees
16 fallbacks or fewer. The extra budget for fixed sizes is `⌈k/5⌉` (`gap`).

**Why three histories suffice under exhaustion.** In `Play`, each observed
first loss can have its own retry. Take the retry chosen after full loss.
Together with the first batch it must pass all three tests in `Certificate`.
After both crashes, any legal partition costs the same (`no_crashes`).
Conversely, reuse that retry after every first loss. For these fixed choices,
more remaining slots can only reduce fallback. After a save, `Tail` combines
losses on the remaining jobs, up to the available slots. The maximum occurs
when each remaining crash takes every offered slot. This proves `three_paths`
for both count and cost. The lower bounds follow by splitting the truncated
subtractions at zero and combining the resulting inequalities for both keys.

**Why early fallback helps.** Select `(k, 2k)` every time. Offer `(k, k)` slots
unless only one save and no crashes remain. In that case offer `(0, 2k)`.
Each save retains exactly `k` fallbacks. For the lower bound, `Can.pool`
shows that with `N` jobs, `C` slots, `L` saves, `F` crashes and count limit `h`,
every winning policy satisfies

```text
(L + F) N ≤ L C + (L + F) h.
```

Weight the inductive bounds after a save and a full crash by `L` and `F`.
The number of slots offered cancels because the choice precedes the outcome.
Here `N = 6k`, `C = 8k` and `L = F = 2`, so `h ≥ 2k`.

## Trading count for cost

Use exhaustion and resizable retries. Charge two abstract units per saved
fallback on A and one on B. The same policy must guarantee both `a + b ≤ h`
and `2a + b ≤ w` for the final counts `(a, b)` on every run. The two maxima
can occur on different runs.

For `k = 16r` with positive integer `r`, there are `96r` jobs. The theorem
`frontier` gives the exact feasible pairs of natural numbers `(h, w)`.
They satisfy `h ≥ 48r`, `w ≥ 58r` and at least one row below.

| First condition | Second condition |
|---|---|
| w + 4h ≥ 272r | w + 2h ≥ 168r |
| h ≥ 50r | w + h ≥ 120r |

At `h = 50r − 1`, the least possible `w` is `72r + 4`. At `h = 50r` it is
`70r` (`jump`). One more permitted fallback saves **2r + 4** units because
the scheduler can change both batches. For 96 jobs the witnesses are as follows.

| Count cap | First (A, B) | Retry (A, B) | Least worst-case cost |
|---:|---:|---:|---:|
| 49 | (0, 50) | (16, 15) | 76 |
| 50 | (24, 14) | (12, 32) | 70 |

## Scope and verification

The [SHRINCS fixed-schedule result](https://github.com/shrincsnet/shrincs.review/blob/2fd483604a8663a5c1fddbe42ed30fa44117e56c/graveyard/GRV-009145.md#L68-L78)
counts slots for a fixed partition without fallback. Here membership may change
and the objective counts saved fallbacks. These bounds concern the stated
scheduling game only. They make no claim about wallet security, transaction
weight or fees.

Run the following in this directory with Lean 4.36.0. No external package is required.

```sh
lake build Challenge Solution Audit
```

[Challenge.lean](Challenge.lean) defines the games and budgets.
[Solution.lean](Solution.lean) imports those definitions and proves the bounds.
[Audit.lean](Audit.lean) checks the examples, prints the axioms of each public
theorem and rejects dependencies outside `propext`, `Classical.choice` and
`Quot.sound`.
