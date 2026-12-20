# How many independent signing jobs can finish after interruptions?

With 100 atomic saves, three attempts per job and a cap of ten jobs per batch,
**four interruptions permit 953 jobs. Five permit 100.** These are worst-case
guarantees for fixed batch sizes, adaptive membership and at most one saved
fallback result after exhaustion.

The [merged shrincs.review entry GRV-009145](https://github.com/shrincsnet/shrincs.review/blob/47b4cadf84c6f2e20dc059a7116e9701274c7d50/graveyard/GRV-009145.md#L68-L94)
covers fixed schedules only. A [separate revision](https://github.com/shrincsnet/shrincs.review/blob/3ac31638a9fc7795d005194d1088b6ce37c3d5f8/graveyard/GRV-009145.md#L96-L154)
gives the 53-job example and the score method for regrouping jobs. It gives
a uniform guarantee for ten saves and `t ≥ 3`. Here the bounds hold separately
for each eligible attempt count and positive cap. No priority is claimed.

## Rules

[Challenge.lean](Challenge.lean) defines `SaveCapacity.Feasible t L B F n`.
All counts are natural numbers.

- Each of the `n` jobs has its own resource with `t` attempts. Jobs can be
  reordered freely. There are no other consumers or losses.
- Before play, fix at most `L` batch sizes, each from 1 to `B`. Choose the
  members from the unfinished jobs before each outcome. The choice can use
  the current balances.
- A save completes the whole batch permanently and advances the plan. The
  final save counts. A job must use a regular attempt if it has one. Only
  an exhausted job can use fallback. At most one such result can be saved
  across the entire plan.
- An interruption discards the whole batch's results. Each selected job
  independently loses zero or one remaining attempt. All positive balances
  in the batch can decrease together. Other balances and the fallback credit
  stay unchanged. Retry the same size with any eligible members.
- Each try eventually ends in a save or an interruption. The strategy must
  work for every allowed loss and any number of interruptions up to `F`.

The [SHRINCS R1 draft](https://github.com/SHRINCS/shrincs-bip/blob/4a01ad55578d83931ffa4b29f6a8931691725a12/SHRINCS.md#L304-L309)
allows the signer to choose the signature type. The
[signing interface](https://github.com/SHRINCS/shrincs-bip/blob/4a01ad55578d83931ffa4b29f6a8931691725a12/SHRINCS.md#L3139-L3155)
accepts `None` for stateless signing. The exhaustion rule here is stricter.
For example, suppose early fallback protects one of two jobs on each try,
and the choice can change on retry. With three attempts each, even five
interruptions leave at least one of the six attempts. Both jobs can then
finish in one save using one fallback. The theorem for this package would
allow only one job with that save budget. The proofs concern scheduling
only and make no implementation or security claims.

## Exact capacities

[Solution.lean](Solution.lean) proves both directions for every job count,
including zero, and every save budget, including zero. Let `B ≥ 1`.

- For `t ≥ 2` and `F = 2t − 2`, **`exact_capacity`** gives the limit.
  Take the first `L` entries of the following sequence, cap each at `B` and sum them.
  For `t ≥ 3` the entries are `1, 1, 2, 4, 5, 6, …`, with entry `i` equal
  to `i` from 4 onward. For `t = 2` they are `1, 2, 3, 4, …`.
- **`full_schedule`** proves that the capped entries in reverse order win
  at the limit. For fewer positive jobs, take the shortest prefix with
  sufficient sum, reverse it and shorten the first batch to fit.
- **`uncapped`** and **`two_attempts`** give closed forms when `B ≥ L`.
  The limit is `L(L+1)/2 − 2` for `t ≥ 3` and `L ≥ 3`. For `t = 2` it is
  `L(L+1)/2` for all `L`.
- For `t ≥ 1` and `F = 2t − 1`, **`exact_drop`** gives the limit `L`.
  Singleton batches attain it. The change need not be strict, for example
  when `B = 1`.

`threshold_examples` proves feasibility at each limit and failure one job
above it. Selected cases include the following.

| Attempts | Saves | Cap | Interruptions | Jobs |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 100 | 100 | 4 | 5,048 |
| 3 | 100 | 10 | 4 | 953 |
| 3 | 100 | 100 | 5 | 100 |
| 3 | 100 | 10 | 5 | 100 |
| 11 | 10 | 10 | 20 | 53 |
| 2 | 10 | 10 | 2 | 55 |

## Proof outline

If a group has at most as many attempts as interruptions left, each job in
it can be forced to use fallback. Thus two jobs with `a ≥ 1` attempts each
cannot share a batch when `2a − 1` interruptions remain. One full loss leaves
`2a − 2` attempts between them and as many interruptions.

At `F = 2t − 2`, interrupt the first batch. Its jobs now have `t − 1`
attempts each and need separate saves on the path with no further
interruptions. This bounds the batch by the saves left. For `t ≥ 3`, a
weighted count over the save and full-loss branches tightens the limits
for two and three saves to two and four jobs.

For sufficiency, assign each job a score `s` with `f + s ≤ 2a`, where `a`
is its balance and `f` counts remaining interruptions. The policy selects
from score groups and preserves the bounds on their sizes after a save
or any partial or full loss. Only the last job can require fallback.

## Build and audit

Use Lean 4.36.0 and its standard library. From this directory run

```sh
LEAN_NUM_THREADS=2 lake build Challenge Solution Audit
```

The solution imports the model directly. [Audit.lean](Audit.lean) prints
the axioms of every public theorem and checks transitive dependencies
throughout the namespace, including private helpers. It permits only
`propext`, `Classical.choice` and `Quot.sound`.
