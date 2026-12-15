# Track 75 · Cubic rank methods and a degree-20 equation

The decisive calculation is an **integer cancellation on every six-summand tensor**.
The Stage 1 probes identified a candidate by interpolation. This track checks its
restriction symbolically, with no sampled tensors. The independent standard-library
verifier visits 9,196,761 orbits of proper colorings, sorts them into 23 weights and
straightens complementary minors in all three modes. Every resulting coefficient is zero.

The four graphs have the ordered blocks in [the proof](PROOF_DRAFT.md). The coefficient
vector of the equation in that graph basis is primitive.

$$
P_{20}=-175P_{H_1}-1440P_{H_2}+3540P_{H_3}+228P_{H_4}.
$$

| Tensor | Value modulo 10007 | Geometric border rank over the complex numbers |
|---|---:|---:|
| Multiplication of two 2 by 2 matrices | 2923 | 7 |
| Three-block reciprocal subset sum | 7203 | 7 |
| Reciprocal Semaev resultant for the curve with constant 7 | 7985 | 7 |

The matrix multiplication value over the integers is −1,318,809,600. The Semaev
calculation also succeeds over the actual secp256k1 base field. The upper bound
uses a full-rank Jacobian of the seven-summand map. Border rank over a finite
field here uses the algebraic closure. Only matrix multiplication has an explicit
seven-term decomposition in this track.

## What the checks establish

* Lean proves polynomial homogeneity, determinant covariance, the coloring
  expansion, the integral Plücker rewrite, the equivalence of the secant ideal
  test with a 16-variable polynomial identity, the three numerical results for the
  36-state evaluator, and Strassen's seven-term identity. It also proves the
  cubic rank, immanant, differential-space, clow and IPS results listed in
  [the status record](TRACK75_LEAN_STATUS.md).
* The identification of the evaluator with the graph sum, the universal orbit
  calculation, and the geometric border-rank deduction are given in the proof
  and checked where finite by Python. There is no Lean theorem asserting the
  universal six-sum identity or the three border-rank equalities.
* The linear bounds hold for fields of size greater than $3(s+1)+1$, including
  all infinite fields. For ordinary three-tensors of side at most five, the
  $(6m-4)s$ bound holds over every field; the symmetric $2ms$ bound retains
  the field-size hypothesis. Ordinary homogeneous polynomials use polarization
  with 6 invertible. The ordinary-cubic claim for every field fails over the
  binary field. With 2 invertible the equality multiplier has rank $2^k$ if
  $1+2^k$ is nonzero and $2^k-1$ otherwise. The certificate has exact degree
  two in $y$ and uses $36k+5$ gates.
* The immanant obstruction concerns arguments based on a uniform matrix-rank
  threshold. It leaves open extra cancellation on the image of a particular
  pencil. The degree-20 example exceeds the one-mode Pieri threshold at dimension
  four. It gives no separation of VP and VNP or exclusion of all linear pencils.

Run the independent check from this directory with
`taskset -c 3 python3 -W error -B verify_track75.py`.
