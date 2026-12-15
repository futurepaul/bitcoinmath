# Track 73 · Rational avoidance and oracle locality

The [Lean entry point](../../../RhoFloor/Frontier/Track73.lean) exports
`RhoFloor.Track73.track73_master_capstone`. The [proof draft](PROOF_DRAFT.md)
gives the constructions. The [build record](TRACK73_LEAN_STATUS.md) lists
the modules, audits and replay commands.

## Which local predicates can be avoided at linear stretch?

An output gate reads four input wires, with repetitions allowed. Each gate can
use its own predicate. The denominator for the percentage is the number of
**local truth tables**. It is independent of how many gates use each table.

| Family | NPN classes | Truth tables | Sufficient output length |
| --- | ---: | ---: | --- |
| All | 222 | 65,536 | |
| Universally affine-cuttable (UAC) | 52 | 7,224 | $m+1$ |
| Degree at most two as a sign polynomial | 181 | 57,574 | $54 L^2(m+1)$, $L\le 19$ |
| Union of the two families | 193 | 58,944 | $19{,}495m+19{,}494$ for mixtures |
| Outside the union | 29 | 6,592 | Degree three, $L\le 7$ |
| One-resilient and outside the union | 2 | 144 | Representatives 0x1ee1 and 0x1be4 |

The union covers **89.94140625%**. The remaining 10.05859375% have both
a quadratic obstruction and a cubic witness. Full parity and its complement
are the only possible exceptions to the cubic bound on the entire cube.
Both are affine over the binary field and belong to the UAC family.

All 896 bent predicates have $L\le9$, including 0x0359, which cannot be
written as an XOR of two linear threshold functions. All 512 tables at
distance one from an affine table are UAC. For $k\ge2$, the XOR of one bit and
the AND of the other $k-1$ bits has $L=2k-3$. This gives $486(m+1)$ for three
bits and $1{,}350(m+1)$ for four. The three-bit bound improves on the Track 66
schedule $803m+400$ for $m\ge1$.

The integer tables encode **rational** polynomials. Each row stores integer
numerators and a positive common denominator. $L$ bounds the sum of absolute
coefficients after normalization to unit margin. For example, in the reduced
multilinear Walsh basis at cost nine, the optimal quadratic for 0x0359 must
have constant coefficient $3/2$ (the unreduced term model permits rewriting a
constant as $(3/2)z_0^2$ without changing cost or margins). The replay checks
this reduced-basis uniqueness by exact elimination, while Lean certifies the
matching natural-number budget floor $L\ge9$ (and $19,7$ for 0x06bd, 0x0679).

## Quadratic maps over the binary field

Write $V(n,D)=\sum_{i=0}^D\binom ni$. If $V(N,D)>V(m,2D)$, a degree-$D$
or lower annihilator supplies an avoided vector of weight at most $D$.
At $m=8$ and $D=2$, the first sufficient $N$ is 18, below $\binom82=28$.
For every fixed positive rational $\varepsilon$, take an integer
$k>1/\varepsilon$, $D=10k$ and $m\ge20k$. Then $N\ge\varepsilon m^2$
suffices. The constants are elementary sufficient bounds.

The rank and bias calculations give parameter codimensions
$\binom{m-2r}2$ and $\binom{m-2r+1}2$ on the rank-$2r$ charts. The
structured results use $2m$ outputs for alternating Toeplitz or Hankel
with $m\ge1$, and $(w+1)m+1$ for bandwidth $w$. For sums of two wedges on six vertices
the six-index Pfaffian separates an explicit point even with 24 input
and only 15 output bits.

## Oracle locality

On 16-bit truth tables, multiplicative complexity at most one has
**zero-certificate complexity nine**. A single bent negative has a positive
completion on every mask of width at most eight. Twelve nine-bit extension
tests suffice. Two layers of oracle gates of width at most six also suffice,
with ordinary Boolean gates for aggregation. Both circuits are exact on
all 65,536 inputs.

Deterministic estimation of the acceptance probability of an arbitrary
black-box gate to additive error $\varepsilon\in(0,1/2)$ needs at least
$\lceil(1-2\varepsilon)2^k\rceil$ distinct queries on every path realized by an
oracle. The worst-case multilinear extension degree is $k$. Parity on 16 inputs
requires 15 binary gates and can be implemented with two nine-bit oracles.

## Scope and provenance

The proofs give finite white-box certificates, with deterministic choices
described in the proof draft. They do not formalize a running-time or bit-cost
model. The rank count is a parameter count. No distributional lower bound
or asymptotic circuit separation follows from the finite oracle examples.

The Stage 1 [blueprint](../../blueprints/alien_hunter_7a/ALIEN_HUNT_7A.md),
[proof notes](../../blueprints/alien_hunter_7a/AVOID_NONLOCAL_PROOFS_7A.md)
and [probe](../../blueprints/alien_hunter_7a/probe_alien7a.py) are unchanged.
The Stage 2 verifier reads the Lean data directly and uses no Stage 1 code.
