# Track 68 · Two-copy Boolean circuit resolvents and cyclic KW rank

The Lean entry point is [Track68.lean](../../../RhoFloor/Frontier/Track68.lean), theorem
`RhoFloor.Track68.track68_master_capstone`. The [proof draft](PROOF_DRAFT.md)
includes the correction to the decoupling argument. [Lean status](TRACK68_LEAN_STATUS.md)
records reproduction commands and exact verifier output.

## Main results

For a Boolean function $f$ on $n$ bits, write $\mathcal M(f)$ for all binary tuples satisfying
$$
\sum_k (x_k+y_k)\Psi_k(x,y)=f(x)+f(y).
$$
Matrix rank always means the rank of the single matrix with rows $x$ and columns $(k,y)$.

| Setting | Lean result |
| --- | --- |
| Any legal $t$-AND network with affine XOR ports | A separated bordered determinant of size $t+1$ gives a witness. The strictly lower part respects all original depth labels. |
| Cyclic coupling | Given a fixed point at each input, the same identity holds whenever each two-copy core has determinant one. |
| Unrestricted labels | Every function has a diagonal witness of size at most $2n$ and a general separated witness of size at most $n+1$. |
| Rank and literal-labelled span programs | A rank-$r$ witness gives $2nr$ rows. A program with $s$ rows gives rank at most $2s$. |
| Single-use internal AND results | The compiled tuple has rank at most $t+1$. Minima exist for all functions. |
| Affine separated entries | Inner product on $2m$ bits has a size-one witness and exactly $m$ AND gates at optimum. |
| Group symmetry | A fixed witness exists precisely when every separating pair has an odd stabilizer orbit on differing coordinates. AND fails for the symmetric group as soon as two coordinates are available. |
| Cyclic symmetry of odd order $m$ | For every invariant function, $r\le mR$ and $R\le r\le \mathrm{MC}_{\mathrm{formula}}+1$. Here $R$ minimizes the largest split character rank across one fixed witness. |
| Dual numbers | The diagonal is the formal derivative. The jump is the evaluated Boolean quotient. The parameter tangent satisfies the trace identity. A perturbation confined to one port has zero anomaly on any single-use circuit. |

## Correction to the Stage 1 claim

**The proposed all-prime upper bound of two on the nontrivial block is false.**
`regular_counterexample` proves that some invariant 101-bit function has fixed witnesses,
and every KW witness has a nonzero frequency of rank greater than two. The action
is the regular cycle. Two generates the units modulo 101, so this example also meets
the single nontrivial irreducible case of the proposal. The proof counts functions
and does not identify one truth table.

The finite five-bit observation survives. The [independent verifier](verify_track68.py)
constructs a fixed tuple for every one of the 256 invariant functions and finds
nontrivial rank at most one. The step from this experiment to arbitrary prime
cycles fails already at the level of affine hulls.

## Scope

The circuit representation follows the affine-port model of
[Hunter 1](../../blueprints/alien_hunter_1/ALIEN_HUNT_1.md).
The two witness chains and symmetry questions come from
[Hunter 2](../../blueprints/alien_hunter_2/IDEAS_AND_KILLS_2.md).
All six source artifacts are unchanged.

The span-program equivalence is a finite pair of reductions. The complexity-class
terminology describes its motivation. The formalization does not model machines,
prove a separation of complexity classes, or establish a general circuit lower bound.
The cyclic measure is used on a specified symmetry class. No claim about a
natural-proofs barrier follows just from that restriction.
