# Track 74 · Algebraic counting, avoidance and gate opening

[Master theorem](../../../RhoFloor/Frontier/Track74.lean) · [Proof draft](PROOF_DRAFT.md) · [Lean status and replay](TRACK74_LEAN_STATUS.md) · [Independent verifier](verify_track74.py)

The entry point is `RhoFloor.Track74.track74_master_capstone`. All imports stay inside Mathlib and Track 74. The three [Stage 1 files](../../blueprints/alien_hunter_6b/) remain unchanged.

## Results

* **Counting.** A quadratic on any finite affine slice has a Dickson elimination trace. The trace proves the signed sum, the exact polar index and the criterion for balance. A circuit with $h$ ordered helper products and an unrestricted terminal layer has an exact counting tree with at most $2^{\min(h,n)}$ leaves. Tseitin compilation yields $h+1$ quadratic constraints on $n+h$ bits and a unique auxiliary assignment per accepting input. The MQ thresholds, tree checkpoint bound and verifier overhead are exact arithmetic inequalities.
* **Arbitrary top gates.** Walsh inversion reduces exact counting at depth one to $2^M$ Dickson terms. Finite averages, Parseval and first differences give Viola's recurrence and error bound. A finite-field powering construction supplies small bias using two field elements. The seed theorem accounts for the three witness queries.
* **Truth tables.** The universal generator has exactly $s^2+(2n+2)s+n+1$ bits. At the requested budget it misses a table at every length $n\ge2$. Independent selector blocks attain the parameter degrees $2^d$ and $2^{d+1}-2$. For at least one normalized depth-one gate, the polar span has dimension $\binom n2+n$. Adding the affine part gives the entire degree-two Reed–Muller space. Conjunction avoids it for $n\ge3$.
* **Opening.** For the four-gate map, 14 active traces among 16 candidate translations recover all 46 images. Four truthful wire replies recover the teacher's witness. For the fixed permutation, any 16 translations cover at most 40 of 64 inputs, and a concrete list attains 40. The verifier also computes the minimum nonadaptive cover of 11 for the four-gate map.

## What the complexity statements require

`enp_bridge` and `nexp_powering` take a fast language class, a hierarchy witness outside it, an easy-witness implication, a sound verifier, and a fast-class membership hypothesis (`V.simulate A ∈ fast`) for the resulting decision language; the implementation-specific runtime argument placing the simulation in `fast` remains explicitly external. The proof constructs the decision test and proves its correctness. `shannon_bridge` takes uniform single-valued avoidance for the explicit family and bit-indexing closure. The proof projects the symmetric game to output bits and rules out infinitely many small lengths. These are conditional transfers. The kernel checks the finite mathematics without complexity assumptions.

There is also a direct width obstruction overlooked in the blueprint. A Boolean function on $M$ bits has degree at most $M$. After composition the degree is at most $M2^d$, strictly below $n$ at both requested widths for $n>0$. Thus `direct_separation` proves that conjunction lies outside both targets. `membership_bridge` only needs the source classes to contain conjunction. Singleton properties fail the exponential density thresholds, which alone does not classify every proof of the separation.

The finite oracle result quantifies over XOR translations of the identity for one specified permutation. Broader black-box algorithms, arbitrary affine linear parts, and general relativization barriers lie outside this experiment. The discount result depends on the actual saving and witness cost. It makes no universal claim about all polynomial or superpolynomial time scales.
