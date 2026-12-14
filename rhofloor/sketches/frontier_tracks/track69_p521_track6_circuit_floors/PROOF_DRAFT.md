# Proof draft

## 1. Coordinates and the analytic inputs

Write p = 2^521 − 1, n = `BitcoinPQShrincsVsP521Floor.p521_n`,
G = `p521_G`, and H(X) = X³ − 3X + b. By
[P521UnconditionalWeil](../../../RhoFloor/P521UnconditionalWeil.lean),
G has prime order n and the entire curve has cardinality n. Thus G generates
the curve. A root of H would yield a nonzero self-inverse point (x,0).
Its order would divide both 2 and the odd number n. This proves the
no-root condition required by `Track24.shortWeierstrassFixedGen`.
The two coordinate projections of `p521FixedGen` are definitionally the
coordinates of kG.

**E1.** Track 6 sums over k in [1,n−1]. Reduction modulo n bijects this
interval with the nonzero residues. For a zero scalar frequency use
`P521UnconditionalWeil.p521_expSum_sharp_weil`. For a nonzero scalar
frequency use [Track 21](../../../RhoFloor/Frontier/Track21.lean)'s
`nist_type_a_neg3_full_E1_sharp_weil`. The additive pair (ξ,η) is nonzero.
The bounds are 4√p when η ≠ 0 and 3√p otherwise. In particular
`p521_paired_single` bounds the complete one-point paired-sine transform
by 2√p. The two-party Gram estimates additionally involve two shifts.

**G4.** For every nonzero c, H(X) and H(X+c) are monic cubics without
rational roots. Both are irreducible. If they shared a factor they would
be equal. But for Δ(X) = H(X+c) − H(X),

    Δ(1) + Δ(−1) − 2Δ(0) = 6c ≠ 0.

Their product is squarefree. Thus
[Track 24](../../../RhoFloor/Frontier/Track24.lean)'s
`shortWeierstrass_primeOrder_full_G4_unconditional` applies for every
nonzero shift, giving Track 6's exact 14√p, 12√p and 6√p + 2 cases.
This also proves `HasCcCosYWeilBound (7/2)`. No numerical test of a sample
of shifts is used in Lean.

**Four shifts.** The remaining premise is [Track 6](../../../RhoFloor/Frontier/Track6.lean)'s
`HasLangSheaf4ShiftBound` at this same generator. It concerns four distinct
translates and nontrivial frequency tuples, with bounds 104√p, 96√p or
72√p + 8. It enters only the mixed-radix box estimate. G4 controls pairs.

## 2. Witnesses and normalized Gram certificates

Put X = 2^396, Y = 2^124 and L = XY. The entry (u,v) uses x = u + Xv.
For a valid x the nonzero scalars representing the two lifts are k and n−k.
Choose the even-y lift. Pair the scalar and ordinate masks by multiplication,
and set the witness T to zero off the valid set. Changing lift negates both
factors. The product agrees in sign with the even-lift scalar parity.

The plateau is sin θ + (1/10) sin(3θ). Its derivative as a polynomial of
sin θ is 13/10 − (6/5) sin²θ, so each factor has peak 9/10. Orthogonality
at the four distinct frequencies ±(q−1)/2 and ±((q−1)/2−1) yields absolute
Fourier mass 11/10 for q = n,p. Factoring the two-dimensional transform
gives 121/100. The sine pair has peak and Fourier mass 1.
`p521_walls` also specializes the one-dimensional optimal-ratio and
zero-crossing inequalities to both moduli.

Use the Track 6 minorants with 10,000 modes. If a is the one-dimensional
minorant mean, write D for the centered paired deviation. Then

    |T| ≥ a²/2 + E,       E = (a²/2)χ(H) + D.

Let μ be the square of the lower endpoint for a divided by two.
The table gives upper bounds for the operator norms of T, D and E divided
by √L. Every norm entry is in units of 10^−23.

| Witness | Interval for 100000a | t | d | e |
|---|---|---:|---:|---:|
| Plateau | [65780, 65781] | 17355 | 14508 | 20002 |
| Sine | [63658, 63659] | 12615 | 12891 | 18036 |

The character norm in the same units is at most 25390. Put
R = (1414214/1000000)·2^260 ≥ √p. The off-diagonal completion factor
including DC is at most 176627/1000. The column estimate uses 178.
A function with Gram diagonal at most A and complete off-diagonal
correlation at most C√p has squared normalized norm bounded by

    (A + Y·C·R·176627/1000) / L.

Write V = X/2 + 2^270. The plateau diagonals are at most (81/100)²V
and (65781/100000)^4 V. The E1 second moment and variance bounds for sine
give X/8 + 2^271 and (1/4 − (63658/100000)^4)X/2 + 2^272.
The correlation coefficients are (7/2) times the squared paired Fourier
mass for T and 31 times the fourth power of the upper endpoint for D.
The operator triangle inequality supplies e.

## 3. Two-party deductions

The weighted partial-to-total sign-rank theorem gives r(t+e) ≥ μ.
The mass per entry is at least m = μ−e, and the absolute bias is at most t.
Track 6's bias-aware threshold theorem and staircase bound 55775/1000
therefore require integer top weight W to satisfy

    W(1 + 55775/1000)t ≥ m.

Unit weights give the majority result. Integer rounding of a real top
gate via the existing Muroga estimate alone would give 32 gates here.
The bound at s = 33 is 416,548,593,784,318,743, larger than either W floor.

For a stronger bound, a separable gate accepts when a(u)+b(v) ≥ θ.
If at least half the columns accept at least half the rows, choose the
column of that group with smallest b and keep its accepting rows. Otherwise
use the other columns, their largest b and its rejecting rows. In either
case the gate is constant on a rectangle retaining at least half of each
side. Iterating over s gates leaves an area A ≥ L/4^s where their outputs,
and hence any Boolean postprocessing, are constant.

Summing the signed minorant there and applying the two operator bounds
to the rectangle indicators gives μA ≤ (t+e)√L√A. Hence μ ≤ 2^s(t+e).
Both certificates satisfy 2^59(t+e) < μ, giving **s ≥ 60**.
The argument tolerates arbitrary output values off the promise.

## 4. Three-party deductions

The mixed-radix bijection preserves mass and bias. For block lengths
(i,j,k), in most-to-least significant order, write B for the paired peak,
F for paired Fourier mass and P for the last-interval completion bound.
Under the four-shift premise the complete correlation is at most
(13/2)F⁴√p. Track 6 bounds the eighth power of the box norm by

    B⁸(2^−i + 2^−j) + (P·(13/2)F⁴·R / 2^k)².

| Witness | (i,j,k) | P | Certified box upper bound z |
|---|---|---:|---:|
| Plateau | (99,99,322) | 143972/1000 | 176994895/10^12 |
| Sine | (99,100,321) | 143531/1000 | 201279483/10^12 |

For the three target classes Track 6 gives respectively
m ≤ sz + (s+1)t, m² ≤ (s+1)z², and m ≤ 2^c z.
The strict inequalities at the preceding integers give the [reported floors](BRIEF.md).
They are integer consequences of these rational certificates. No global
optimization over masks, splits or completion methods is asserted.

## 5. Compressed inputs

At a valid x the even prefix selects k, and the odd prefix selects n−k.
Fixing the even prefix yields the original problem. Two-party restriction
takes a submatrix and composes each gate with the two input maps, preserving
weights. In three parties the embedding acts separately on each coordinate,
so a function missing coordinate j continues to miss j. This preserves
the parity decomposition, symmetric count and protocol partition without
increasing their sizes.
