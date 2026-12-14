# Track 65 • Stage 2 results

The Lean entry point is `RhoFloor.Frontier.Track65`. Its theorem `RhoFloor.Track65.track65_master_capstone` bundles 41 statements. The end of the module compares each complete component type with its corresponding conjunct by `Lean.Meta.isDefEq`.

## Clean reversible computation and communication

* For any odd permutation on $N\ge4$ bits with multiplicative complexity at least $L$, every clean implementation has at least $L+1$ Toffolis. The proof applies the forward span filtration and the Grassmann cut bound to actual gate lists. The equality case gives an even encoding at each cut.
* In any binary basis with $N\ge4$, inversion costs at least $2N-2$ clean Toffolis. Cubing in odd dimension $N\ge5$ costs at least $(3N-1)/2$. For the four-bit inverse in a specified tower basis, MC and the minimum garbage-allowing count both equal five. The clean minimum lies in $[6,20]$. Lean checks both gate-list witnesses.
* With unrestricted local registers, an operation crossing a cut communicates at most one bit. Weighted cut communication is at most maximum edge congestion times $c+2t$. For reversal of a side-$L$ grid with $L\ge2$, the exact lower bound is $2dL^{d-1}\lfloor L^2/4\rfloor$. A CNOT routing construction gives an upper bound $6dL^dL$. On expanders the normalized potential is at most $2|E|/\phi$ for positive congestion and expansion.

The reverse-product viewpoint and the shared forward/backward span are credited to `/home/futurepaul/dev/cave-math/geometry/reverse/finite/README.md`. The finite-field witness uses the Stage 1 five-product equations.

## Proof DAGs and the three-sector lock

For $n\ge2$ take $M=2n-3$. The commutator target has zero signed path chain, proof size at least $n+1$ after arbitrary finite acyclic definitional extensions, and exact base-presentation van Kampen area $2n$. The bound covers both Track 59 and Track 56 programs. It uses the diagonal of a skew-valued Schreier invariant and a rational column-rank test. A partial path automaton on $m$ states, completed with one sentinel, proves the sector subgroup exclusion for every $m\ge1$. For tuples of visits with explicit cumulative variation bounds $V_i$ and defect $D$ ($k\ge1, s>0$), the variation result gives an approximating family $A$ of span rank at most $s+k$ within uniform error at most $k(\sum_i V_i)/s + (k-1)D$.

## Binary two-sweep bounds and the three-sweep limitation

For $B\ge128$ and $2^B\le N$, the following strict bounds apply to two non-cascading CNOT sweeps and to the off-diagonal fill of any unit-triangular PLU factorization, with arbitrary row and column permutations.

| Input family | Lower bound | Construction or assumption |
| --- | --- | --- |
| Legendre–Hankel matrix at prime $p=N$ | $pB^2/150$ | Direct Weil overlap estimate |
| Diagonally completed binary matrix of any size $N$ | $NB^2/150$ | `SmallOverlap`, implied by the stated parity-bias test |
| A matrix with all leading minors one for every size $N$, including $2^B$ | $NB^2/400$ | Unconditional construction using a prime-sized corner and greedy diagonal completion |

The prime-free transfer has an explicit input hypothesis. No unmerged code-family theorem is assumed. The unconditional family uses Bertrand's theorem. The PLU theorem quantifies over all factorizations, even when the given matrix is singular. For the completed families the leading minors guarantee determinant one.

**Correction to Stage 1.** At $B=129$, the proposed ceiling-based last exponent 66 violates the $132N$ budget. The checked construction uses $\lfloor B/2\rfloor+1$. This agrees with Stage 1 for even $B$. Its literal lower, upper, lower sweeps on `Fin (2^B)` use at most $132N$ gates. At every pair of thresholds the deletion and path budgets defeat the two specified rigidity tests. This is a limitation of those tests. Path counts can include cancellations and give no rigidity lower bound on the constructed matrix.

## Open problems

**WL65-B1 remains open.** The subgroup exclusion does not establish a proof-size lower bound on the full locked binary counter machine.

**WL65-B2 remains open.** The three-sweep example leaves superlinear three-sweep lower bounds open. The clean inversion result leaves a $2N-1$ lower bound open, as well as the further ancilla-free improvement on even permutations.

See `PROOF_DRAFT.md` for the proofs, models, and scope, and `TRACK65_LEAN_STATUS.md` for the reproducible audit.
