# Track 66 · Stage 2 formalization

The Lean entry point is `RhoFloor.Frontier.Track66`. Its theorem
`RhoFloor.Track66.track66_master_capstone` combines all 113 public component
theorems. The Stage 1 sources are unchanged.

## What the bounds say

| Result | Checked finite statement |
| --- | --- |
| Arbitrary mixed three-input Boolean tables | For $m\ge1$, every $N\ge803m+400$ suffices, including odd $N$. |
| Signed AND-XOR gates | The fixed step works for even $N\ge400(2m+1)$. The Stage 1 telescoping schedule works for even $N\ge650(2m+1)$. |
| Binary strip | For $1\le r<t\le N$ and $\dim K\le d$, the condition $d+r(t-r)+2\le(t-r)N$ suffices. Every translate by $K$ has strip rank above $r$. |
| Tiling | Under the same cap, every translate needs at least $\lfloor N/t\rfloor$ changed entries to reach rank $r$. |
| Rank-distance code | A code $W$ of minimum rank at least $2r+1$ works whenever $\dim K<\dim W$. The Gabidulin instance has dimension $N(N-2r)$ for $2r+1\le N$. |
| Dense quadratic printer | Branching on $\min(t,m)$ variables works at $k\ge\binom{m-t}{2}+m+1$ with natural subtraction. |

The fixed-step improvement comes from choosing a coordinate by a weighted sum of two
trace contributions. AM–GM then bounds their product with a factor four to spare
relative to separate good-half bounds. The proofs of the requested $1400(2m+1)$
and $2803m+1400$ statements follow from the stronger fixed-step results.

The mixed theorem accepts an arbitrary Boolean function of three wires at each
output. Wire repetitions allow smaller locality. A checked truth-table enumeration
feeds Track 60's peeling and avalanche theorem or the new rational signing argument.
The hard branch restricts to exactly $400(2m+1)$ coordinates, so its parity
requirement never propagates to the full printer.

## Limits of the certificates

* The Boolean moment bound uses the actual parity-restricted square-free feature
  count. The swapped-sum ceiling applies to every binary matrix satisfying the
  stated certificate inequality.
* For an indexed error family, the collision average equals the pair-rank sum and
  the squared syndrome-count average. The lower bound survives arbitrary input
  distributions. A separate theorem expands the column-ball syndrome count by
  Walsh characters.
* A short closed Kikuchi walk cannot see signs below the even-cover girth.
  The positive even trace is at least one. Restricting the first input proves
  both sign failure and uniform error at least one for every real degree-three
  polynomial. The two one-sided bounds give the conditional middle-band result.

The Lean results are mathematical existence, identity and soundness theorems.
They include the rational barrier step, the full schedule induction, actual
bit fixing for the strip and affine unions, and the quotient counting argument.
They do not provide an extracted polynomial-time implementation or a formal
bit-complexity theorem. The verifier independently implements finite examples.
The Steiner plane check, the Stage 1 multi-block polynomial example and the
asymptotic algorithm analyses remain computational or prose companions.

**Open wishes.** WL66.1 still asks for explicit rigidity past the stated
correlation barriers. WL66.2 still asks for worst-case middle-band Goldreich5
avoidance and efficient worst-case constant-rate dense bilinear or subquadratic
quadratic-printer avoidance. Counting quotient classes alone gives no efficient
decoder or efficient enumeration for arbitrary large quotient dimension.

See [the proof draft](PROOF_DRAFT.md) for the proof structure and
[the Lean status](TRACK66_LEAN_STATUS.md) for reproducible checks.
