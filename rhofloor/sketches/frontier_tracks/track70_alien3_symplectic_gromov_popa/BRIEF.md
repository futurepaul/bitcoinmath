# Track 70 · Boolean symplectic capacity and finite phase states

The [Lean umbrella](../../../RhoFloor/Frontier/Track70.lean) exports
`RhoFloor.Track70.track70_master_capstone`. The main circuit result is
[`fanout_wall`](../../../RhoFloor/Frontier/Track70Circuit.lean).
For every finite binary vector space, any output in the final wire span
of a legal Track 58 circuit with at most three AND gates has reduced
capacity at most **1/2**. The proof allows constants, unrestricted XOR,
reuse of every earlier gate on either input, and arbitrary depth.

The two-AND circuit for $x_0x_1x_2$ attains equality in Lean. A separate
integer calculation in [the verifier](verify_track70.py) finds **35/64**
for a four-AND circuit on six inputs. The latter calculation is a
reproducible finite witness outside the kernel proof.

## Results and conventions

- A phase label is a shift and a linear functional. All Pauli coefficients,
  purities, Hilbert–Schmidt energies and Floquet entries are rational.
  Popa energy here means the average squared normalized projection norm
  over the twisted shift basis, as in the Stage 1 finite model.
- The support is Arf-zero. Every supported triangle has zero area.
  The exact stabilizer is isotropic. The quotient has a nondegenerate
  alternating form and a well-defined squared ambiguity function.
- The capacity lies in $[0,1)$ and vanishes exactly on degree at most two.
  It survives affine input changes, addition of any quadratic or affine
  form, and dummy inputs. Two nonquadratic factors obey the minimum law.
  **A quadratic factor leaves the other capacity unchanged.** This
  distinction is necessary because the zero-dimensional quotient scores zero.
- The cylinder estimate is $1-c\ge 4/2^n$ for $n\ge 2$. The natural-number
  exponent formulation uses $1/2^{\max(n-2,0)}$ for every $n$.
- The full affine-flat nerve has an explicit contraction on quadratics.
  A linear variable gives a chain contraction in the monochromatic
  component complex over the binary field, in quantum grading one.
- For a bent quadratic with polar operator $J$ relative to the chosen
  symmetric Walsh pairing, **$U^3=\pm I$ holds exactly when $J^2=I$**.
  The sign is then positive. Bentness alone fails already on the path
  quadratic $x_0x_1+x_1x_2+x_2x_3$.

## Reading order

[Proof draft](PROOF_DRAFT.md) gives the algebraic arguments and their
Lean names. [Lean status](TRACK70_LEAN_STATUS.md) records the module
counts, resource-limited commands, audit, verifier output and mutation checks.

The three original inputs are preserved in
[the blueprint directory](../../blueprints/alien_hunter_3/).
The proofs concern these finite analogues. No asymptotic circuit
separation, general five-variable wall, infinite-factor rigidity,
or Betti-number classification is asserted here.
