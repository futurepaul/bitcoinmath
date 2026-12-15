# Round 15A · What higher degree buys for binary matrix products

Paul, the clean product map has a deterministic avoider even when both
linear coordinate systems are hidden. Its eliminated Boolean Polynomial
Calculus refutation degree is exactly **$r+2$**. Adding a single arbitrary
error per row already defeats the identity target. The clean-map result
does not construct matrices rigid against growing row sparsity.

Two separate results concern the gate library. A two-price rational
signing algorithm gives **$4.309(m+1)$** for signed 0x03fc and
**$5.309m+4.309$** for the mixture with 0x3cc3, rounding up. The twin
projective-plane example has minimum missed weight **five** for every
prime power $q\ge2$.

See [the proofs](HIGHER_ORDER_UV_PROOFS_15A.md) for the degree convention,
hypotheses and algebra, and [the verifier](probe_alien15a.py) for the
exact finite checks.

## Probe 1 · Degree depends on the presentation

The wire model uses all local vanishing equations with degree-bounded
multipliers. Odd SOS degrees add ideal multiples while the square roots
still have degree at most $\lfloor D/2\rfloor$. SA also requires
nonnegative consistent marginals, with those same ideal multiples.
The target in the first five rows is the decoded identity.

| $(n,r)$ or class | Wire SOS | Wire SA | Eliminated Boolean PC |
|---|---|---|---|
| $(3,2)$ | First refutation 3 | First 3 | First 4 |
| $(4,2)$ and $n\ge4,r=2$ | First 2 | First 3 | First 4 |
| $(4,3)$ | Passes 3, unrestricted 4 open | Passes 3 | First 5 |
| $(5,3)$ | Passes 3, unrestricted 4 open | Passes 3 | First 5 |
| $(7,3)$ | Passes 3, unrestricted 4 open | Passes 3 | First 5 |
| $r\ge3$, any decoded target of rank $>r$ | First degree in $[4,r^2+3r+1]$ | Also passes all $2D\le r$ | First $r+2$ |

* **15A-1A.** At rank two the two products share a mask. The three-index
  degree-two Gram has rank 11. The three-index degree-three negative
  square sum is $-295/1024$. Four indices already give $-7/576$ at
  degree two. Both identities are reduced modulo the exact gate rows.
  Hence a first wire SOS degree $D^*(r)$ independent of $n$ is impossible.
* For $r\ge3$, change only third moments of round 14A's hyperbola law.
  The degree-one Gram keeps its $1/6$ pivot floor. At $(7,3)$ there are
  189 wires, 196 outputs and 27,391 distinct triple moments prescribed
  by lifted tree equations. At rank three opposite signs in a row give
  a degree-four square of expectation $-9/4$ **if the old pair moments
  are retained**. The unrestricted degree-four question survives.
* **15A-1B.** Binary minor descent proves the upper bound. The lower
  bound uses a homogeneous square-zero ring, restriction by inner index
  and a gluing argument for syzygies. It rules out degree falls in a
  dynamic derivation. The verifier finds top multiplication ranks
  $(16,384,4280)$ at $(4,3)$, $(25,750,10550)$ at $(5,3)$,
  $(49,2058,40964)$ at $(7,3)$ and $(25,1000,19175,234000)$ at $(5,4)$.
  It checks 126 descent identities in the last case.
* A real eliminated equation written as one product of $r$ AND spins has
  degree $2r$. Its degree cost differs from the binary quadratic and
  from using the whole local fiber ideal. Whole-output parity cancellation
  alone never refutes clean $UV$. General Kikuchi and eliminated real SOS
  thresholds are unresolved here. Ordinary multiplication over the reals
  would encode a different problem.

## Probe 2 · White-box detection and row errors

| Tier | What can be certified | What is still needed |
|---|---|---|
| A, clean linear scramble | Solve for adjoint pairs of the polarization. Split a matrix algebra, recover an output basis and verify the oriented tensor rank and linear terms. Return the recovered identity. | The decoded quadratic map or an explicit elimination giving it. Arbitrary hidden nonlinear preprocessing is outside the promise. |
| B, at most $s$ changes per row | In the specified error coordinates, $r+1$ disjoint supports of width $w=\lfloor n/(r+1)\rfloor$ have exact radius $w$. The maximum radius for rank one is $\lfloor n/2\rfloor$. | General explicit row rigidity. For $r\ge1$ every matrix is hit at $s\ge\lfloor(n-r+1)/2\rfloor$. The gap between these bounds is real. |
| C, Goldreich | Minimum nonzero-functional polar rank $2r$ for $UV$, at most 2 on any nonempty distinct-slot $P_5$ family. Four concrete $P_5$ outputs give a binary degree-two contradiction on odd targets. | No universal high-degree conclusion for arbitrary $P_5$ hypergraphs, and no avoidance result for the expanding case. |

The scrambler uses independent invertible binary changes on all inputs
and outputs. The recovery routine receives only the dimensions, values
on basis inputs and polar tensor. The original transformations are used
afterward to verify the answer.

| $(n,r)$ | Ambient ranks during splitting | Avoided word in scrambled output coordinates | Decoded rank |
|---|---|---|---|
| $(3,2)$ | $6,3$ | 0x64 | 3 |
| $(4,2)$ | $8,4$ | 0x4c6a | 4 |
| $(4,3)$ | $12,4$ | 0xb27f | 4 |
| $(5,4)$ | $20,5$ | 0x139d83 | 5 |

At $(3,2)$ all 4,096 inputs miss and the 511 nonzero functionals have
polar ranks $4,8,12$ with counts $49,294,168$. A linear perturbation
with unchanged polarization fails the final coefficient check.
The tests for ranks zero through two at $n=3$ give maximum row radii
$3,1,1$. No equivalence between a hidden output basis and the sparse
error coordinates is assumed.

## Probe 3 · Signed gates, low weight and matched groups

| Class | Result | Scope of the check |
|---|---|---|
| Signed product XOR pin | $N\ge\lceil4.309(m+1)\rceil$ | Two exact quadratic price tests per branch, both branches used at $m=6,N=31$, zero hits out of 64 |
| With signed ternary XOR | $N\ge m+\lceil4.309(m+1)\rceil$ | Binary elimination on dependent affine outputs, otherwise use the signed theorem |
| Twin $PG(2,q)$ | Minimum missed weight 5 | At $q=4$, $m=189,N=210$, 1,120 six-cycles, 22,156 old replays, all $3^{10}$ active colorings fail for the chosen witness |
| Matched MUX and AND groups | Exact wire SOS degree 4 on the $3\times2$ rectangle, degree 3 after forced XOR reduction | For each predicate 180 degree-three lifted quadratic equalities and Gram rank 8. Level-two cancellation forces opposite signs on the same selector pair. |

The signing gain uses a variable target weight and separate charges
for the two rank-one directions. The two losses at absolute margins
one and three agree exactly. The proof uses a fixed rational rounding
grid, including at arbitrarily large leverage. This improvement was
obtained at quadratic degree. Substituting an unrestricted weight-three
linear relation at a pin still loses a quadratic threshold.

For the twin graph, cancel each pin and use the two copy bits at a
vertex as a binary vector. The three nonzero vectors give a coloring
test. One positive edge on a six-cycle and four outside edges force
a loop after contraction. In the verifier the five positive edges
are $1,7,27,30,45$ in zero-based order. Set only the first output of
each corresponding twin. The proof covers all lower weights without
enumerating all weight-four words.

On matched groups with at least three selectors per participating group,
a cycle in the selector/group incidence graph suffices for deterministic
linear-time avoidance. The argument uses nonconstant target signs
to force the binary restriction, then cancels the resulting parities.
It gives no unrestricted bipartite density threshold. The general
unsigned targets near $2m$ and $m$ also remain open here.

## Three proposed zero-sorry Lean targets

These are estimated scopes for a later formalization. No Lean files
were changed and none of these estimates has been build-tested.

1. **Rank-three extension obstruction, about 100–150 lines over $\mathbb Q$.**
   Assume a linear functional on six Boolean spins with the two signed
   parity relations through degree four. Derive the three pair-product
   identities, then the square value $-9/4$ under the prescribed pair
   correlations. Only one row and two entries are needed.
2. **Two-price scalar bound, about 140–210 lines over $\mathbb Q$.**
   Prove the two quadratic inequalities on the two intervals by completing
   squares or translating to the endpoint. Deduce the common rounded
   loss for $t\in\{1,3\}$ and the final scalar budget. Keep the matrix
   signing step a separate theorem.
3. **Disjoint-block row radius, about 150–240 lines over ZMod 2.**
   Use a nonempty dependence on $r+1$ rows. Count its union of supports,
   bound the union of error supports and derive the contradiction for
   $s<w$. Erasing one block gives equality. Use the dependence as an
   explicit hypothesis in the counting lemma.

## Reproduction and verdict

Run from this directory with the standard library only.

~~~sh
nice -n 10 taskset -c 4 python3 -W error -B probe_alien15a.py
~~~

The script checks finite instances and rational identities, including
an AST audit of calls to every top-level function. The proofs carry
the universal quantifiers. The clean product, the row-sparse problem
and general local avoidance have different answers. The most useful
remaining concrete question is whether unrestricted degree four separates
$I_4$ at rank three. The existing square rules out retaining the
hyperbola correlations, leaving the new pair moments to be determined.
