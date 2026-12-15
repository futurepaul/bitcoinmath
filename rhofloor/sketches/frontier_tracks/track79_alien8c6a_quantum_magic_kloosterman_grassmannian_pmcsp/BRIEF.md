# Track 79 · Phase states, binary Grassmannians and partial truth tables

[Proof guide](PROOF_DRAFT.md) · [Build and audit record](TRACK79_LEAN_STATUS.md) · [Lean capstone](../../../RhoFloor/Frontier/Track79.lean) · [Finite checks](verify_track79.py)

The 79 conjuncts of `RhoFloor.Track79.track79_master_capstone` cover two independent groups of results. Multiplicative complexity (MC) counts binary ANDs in unrestricted acyclic circuits with free affine operations over $\mathbb F_2$. Statements about a circuit of size $s$ apply to a minimum circuit whenever its size meets the stated lower threshold.

## Phase states and interactive proofs

For $f:V\to\mathbb F_2$ on a finite binary vector space of size $N$, put $\psi_f(x)=(-1)^{f(x)}/\sqrt N$ and $\Xi_f(a,b)=\sum_x\psi_f(x+a)\psi_f(x)(-1)^{b(x)}$ for $a\in V$, $b\in V^*$. With normalized Walsh coefficients and $U=\|(-1)^f\|_{U^3}$, Lean proves

$$
N^{-1}\sum_{a,b}\Xi_f(a,b)^4=U^8>0,\qquad
M_2=-8\log_2 U,\qquad
D=N^{-1}\sum_a\|\widehat{(-1)^{\Delta_a f}}\|_1.
$$

**The normalization matters.** For $N=2^n$, division by $2^{2n}$ gives $U^8/N$, strictly smaller than $U^8$ when $n>0$. The zero function already gives $1/N$ versus $1$. At density $p=\mathrm{wt}(f)/N<1/2$, $U\ge1-2p$ and $M_2\le-8\log_2(1-2p)$.

Every legal circuit of size $s\ge1$ computing $f$ gives at most $2^{s-1}$ affine cells on which $f$ agrees with a quadratic. For complex stabilizers in affine-support phase normal form,

$$
\chi,\xi\le2^{s-1},\qquad F_{\rm stab}\ge2^{-(s-1)},\qquad M_2\le4(s-1).
$$

The lower bound $\mathrm{MC}(f)\ge1+M_2/4$ requires $\mathrm{MC}(f)\ge1$. Affine functions have zero MC. The six-bit phase $(x_0x_1+x_4)(x_2x_3+x_5)$ has exact MC three. Applying Hadamards on bits 4 and 5 followed by CZ gives the phase $x_0x_1x_4+x_2x_3x_5$ of exact MC four. Both have $U^8=(11/32)^2$.

Over any finite field $F$ with its $\mathbb F_2$-algebra structure let $\epsilon(t)=(-1)^{\mathrm{Tr}(t)}$ and $K(u)=\sum_{x\ne0}\epsilon(ux+x^{-1})$. With $0^{-1}=0$, $a\ne0$ and $c^2+c=ab$,

$$
\sum_x\epsilon((x+a)^{-1}+x^{-1}+bx)
=2\epsilon(a^{-1})+K(c^2/a)+K((c+1)^2/a).
$$

The root hypothesis implies $\mathrm{Tr}(ab)=0$. Both roots and $b=0$ are allowed.

| Uniform questions | Deterministic local optimum | Quantum certificate | One bit from Alice |
|---|---|---|---|
| CHSH | $3/4$ | Exact SOS and $\langle\beta\rangle\le2\sqrt2$ for self-adjoint involutions with the stated commutations and a normalized positive state | $4/4$, exactly one AND for $xy$ |
| Magic square | $8/9$ | Nine symmetric $4\times4$ Pauli observables with commuting contexts, correct signs and perfect correlations | $9/9$, at most two ANDs, one shared product suffices |

For every finite field, every $n\ge0$ and polynomial with individual degree bounds $d_i$, sum-check has honest acceptance one and false-claim acceptance at most $(\sum_i d_i)/|F|$. The prover may depend on the full preceding challenge transcript. Challenges are independent and uniform.

## Grassmannians, total and partial MCSP

Let $n=|J|$ for a finite ordered index set, $M_k=\binom nk$, $N=2^n$. The binary Plücker cone includes zero for $k>0$. For $1\le k<n$ its indicator has ANF degree at most $M_k-n$. All lower bounds in the table are truncated at zero.

| Predicate | Range | ANF degree | MC lower bound | MC upper bound |
|---|---|---|---|---|
| $\widehat{\mathrm{Gr}}(2,n)$ | $n\ge3$ | $M_2-n$ | $M_2-n-1$ | $7M_2-7$ |
| Total $\mathrm{MCSP}_{n,1}$ on $N$ input bits | $n\ge3$ | $N-2n-1$ | $N-2n-2$ | $N+6M_2-n-8$ |
| $\widehat{\mathrm{Gr}}(3,n)$ | $n\ge4$ | between $M_3-3(n-3)-1$ and $M_3-n$ | $M_3-3(n-3)-2$ | $9M_3+(3n^2-n-28)/2$ |

The cubic selector uses at most 39 gates at $n=4$, within the advertised 44. All 16 inputs there are accepted. The cone consists exactly of cubic coefficient vectors realizable by at most two ANDs for some choice of lower-degree terms. The literal homogeneous representative can cost more. Lean proves that the five-variable pure cubic with lexicographic coefficient mask 507 is decomposable in degree three and has MC greater than two.

For every finite simple graph with $v$ vertices and $e$ edges, the padded sample uses $2v$ variables and exactly $3v+e+1$ distinct queries. Lean proves that a one-AND completion exists exactly when the graph is 3-colorable. A certificate consists of three affine forms. For explicitly listed sample strings this gives NP-completeness by the standard NP-completeness of 3-COLORING. The finite reduction, injection and certificate equivalence are formalized. The complexity-class conclusion uses the usual polynomial-time encoding argument. Total one-AND recognition is in P by binary interpolation and pivot reconstruction.

Greedy prefix extension with zero tie-breaking stays at zero on any repetition-free order if zero and all unit strings are accepted. This applies to positive-rank Plücker cones and to truth tables with budget $s\ge n-1$.

In $\Lambda^3(\mathbb F_2^6)$ the tangent form has wedge rank three and a four-AND realization modulo quadratics. The elliptic representative has a five-AND realization. The paired values $(\Phi_2,I_6)$ are $(0,0)$ for tangent, $(1,0)$ for hyperbolic and $(1,1)$ for elliptic. The Boolean Arf polynomial has **120 quintic and 240 sextic terms**. Lean checks their support shape, the representatives and the split. The independent verifier identifies the polynomial with the elliptic orbit indicator on all $2^{20}$ masks. The four-AND exclusion for the elliptic class remains unproved here. Separation by the invariant alone does not give that exclusion.
