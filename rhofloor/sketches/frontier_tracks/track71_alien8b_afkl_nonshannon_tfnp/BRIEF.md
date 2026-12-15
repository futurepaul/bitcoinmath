# Track 71 · Routing, information bounds and clow cancellation

The [umbrella](../../../RhoFloor/Frontier/Track71.lean) exports
`RhoFloor.Track71.track71_master_capstone`. Its conjunction contains all
165 component theorems, including the hypotheses of the conditional results.
All dependencies outside Track 71 are Mathlib modules.

## What the network argument proves

Fix a positive rational factor $\alpha$. Assume that any rate-one
unit-capacity undirected bit protocol of the specified acyclic form has a
fractional routing at rate $1/\alpha$. Then **every fan-in-two Boolean
circuit for cyclic shift** on $n\ge4$ bits, with arbitrary binary gates
and unrestricted fan-out, satisfies

$$
n\big(\lfloor\log_3(n/4)\rfloor+1\big)\le 8\alpha S.
$$

Each output reads its actual wire. Injectivity follows from shift correctness.
A copy chain at each wire makes the maximum degree three and uses at most
$4S$ edges, which also gives the requested $4S+2n$ version. The Lean
construction supplies local functions and a delivery proof for every shift.
**The general coding-to-flow comparison remains a hypothesis.**

The directed butterfly has routing rate $1/k$ and exact XOR recovery.
For the undirected two-source graph, a routing and a two-edge cut give
rate one. The spectral theorem compares any positive feasible all-pairs
flow with every nontrivial cut under a Rayleigh gap bound.

## Exact finite results

| Bipartite instance | Edges | Intra-part pairs | Routing and directional Shannon optimum |
| --- | ---: | ---: | ---: |
| $K_{2,3}$ | 6 | 4 | $3/4$ |
| $K_{3,3}-e$ | 8 | 6 | $2/3$ |
| $K_{3,3}$ | 9 | 6 | $3/4$ |

Both models have explicit attaining witnesses. The Shannon proof takes
local causality, zero-error decoding identities, subadditivity, and
directional entropy budgets as the interface to a protocol.

The Vamós block programs have exact rational optima
$1>33/34>15/16$. The three witnesses establish feasibility in their
respective inequality systems. This does not establish realizability by
random variables or linear codes.

The finite search reductions include padding for PPP and the preimage
oracle equivalence. The two four-bit predicates `0x1ee1` and `0x1be4`
are affinely equivalent and each has three width-two linear clauses per
output value. Exact duals exclude every quadratic sign representation.
The other two predicates have explicit margin-one quadratic witnesses.

The Mahajan–Vinay involution preserves the multiset of directed arcs.
Over any commutative ring all signed non-cover terms cancel. On the
all-ones matrix the unsigned sum exceeds the cover sum **exactly from
$n=3$ onward**. At dimension two there are only the two covers.

[Proof draft](PROOF_DRAFT.md) gives the constructions and scope.
[Lean status](TRACK71_LEAN_STATUS.md) records build and audit evidence.
The [independent verifier](verify_track71.py) uses only the Python standard library.
