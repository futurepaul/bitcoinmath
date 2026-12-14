# Track 47 formalization brief

The [Lean umbrella](../../../RhoFloor/Frontier/Track47.lean) combines 33 results in `RhoFloor.Frontier.Track47.track47_master_capstone`. The [proof draft](PROOF_DRAFT.md) gives the arguments. The [status report](../../../RhoFloor/Frontier/TRACK47_LEAN_STATUS.md) records the declarations, import closure, axiom transcript and reproducibility checks.

## What the capstone proves

Rows are in Lean conjunction order. Width means the width parameter of the coefficient cut. All stated PC and certificate degree lower bounds rule out refutations below the indicated degree. They do not require the underlying system to be unsatisfiable. Row 31 supplies unsatisfiable examples.

| # | Theorem | Statement |
|---|---|---|
| 1 | `quadExt_hasFactorRank_mul_bound` | On a finite cut over a field, a width-W border coefficient matrix with t split product gates of individual degree at most d gives factor rank at most W(d+1)^(2t), hence W·4^t at d=1. |
| 2 | `crossExt_hasFactorRank_mul_bound` | Products of a left function and a right function cost W(d+1)^t, hence W·2^t at d=1. |
| 3 | `extIPS_specialize` | Substitution in the functional linear IPS identity makes the extension terms zero and gives a base reciprocal certificate. |
| 4 | `secp256k1_S3_ext_roABP_IPS_lb` | secp256k1, two 85-bit blocks, 2^41 < W·4^t. |
| 5 | `p521_S3_ext_roABP_IPS_lb` | NIST P-521, two 174-bit blocks, 2^85 < W·4^t. |
| 6 | `secp256k1_S4_ext_roABP_IPS_lb` | secp256k1, three 64-bit blocks, 2^28 < W·4^t. |
| 7 | `p521_S4_ext_roABP_IPS_lb` | NIST P-521, three 130-bit blocks, 2^61 < W·4^t. |
| 8 | `S5_ext_roABP_IPS_lb` | On the S₅ diagonal cut with sizes a and b, min(⌊((a−3)₊+40)/41⌋,⌊(b+7)/8⌋) ≤ W·4^t. |
| 9 | `secp256k1_S5_ext_roABP_IPS_lb` | secp256k1 diagonal cut with both sizes at least 2^51, 2^45 < W·4^t. |
| 10 | `p521_S5_ext_roABP_IPS_lb` | NIST P-521 diagonal cut with both sizes at least 2^104, 2^98 < W·4^t. |
| 11 | `chainedQuadExt_rectangle_freeze` | Two b-valued labels per side and gate give simultaneous constants and factor rank at most W on a rectangle retaining at least b^(−2t) of **each side**. No degree bound enters. |
| 12 | `depthDelta_quadExt_PC_deg_lb` | A compatible specialization takes any dynamic PC derivation of budget D to a base derivation of budget 2^Δ D. |
| 13 | `depthDelta_quadExt_NS_deg_lb` | The same transfer holds for static ideal membership with the sum of factor degree budgets bounded by D. |
| 14 | `secp256k1_S3_ext_PC_lb` | At depth one the secp256k1 S₃ degree is at least 23. |
| 15 | `p521_S3_ext_PC_lb` | At depth one the P-521 S₃ degree is at least 45. |
| 16 | `secp256k1_S4_ext_PC_lb` | At depth one the secp256k1 S₄ degree is at least 21. |
| 17 | `p521_S4_ext_PC_lb` | At depth one the P-521 S₄ degree is at least 38. |
| 18 | `affine_cut_trap` | The single cut of weights 1,2,4,8 at value 5 in the field of order 31 selects precisely the Boolean vector (1,0,1,0). |
| 19 | `mod2_cutRank_rigidity` | For every rectangular integer matrix, binary rank is at most rational rank. |
| 20 | `z2_localized_subspace_mod2_dim` | Reducing all integral points in a rational subspace preserves at least its rational dimension. Apply to an annihilator to obtain the required lower bound on its reduction. |
| 21 | `mod2_sliceRank_rigidity` | For any nonempty finite family of finite modes and any integer entries, binary slice rank is at most rational slice rank. |
| 22 | `mod2_diagonal_ghost_separates_cw` | For every d ≥ 4 and integer G, the rational slice rank of Δ₃(d)+2G is at least d, and that of little CW on d coordinates is at most 3. |
| 23 | `odd_parity_CP_counterexample` | The ordinary CP rank of the 2×2×2 odd-parity table is exactly 2 over the rationals and 3 over the binary field. |
| 24 | `odd_card_hyperplane_split` | A Boolean predicate on a finite odd set has an odd fiber. |
| 25 | `mod3Tseitin_chained_sparseExt_syzygy_deg_lower` | With ≤2s direct original bits per gate, 3 c_den (2st+D+1) < c_num n excludes degree-D extended syzygies. This includes fan-in two at s=1. |
| 26 | `mod3Tseitin_quadChain_lower` | Adding one quadratic gate and equation at a time, even with dense inputs, 3 c_den (D+t+1) < c_num n suffices. |
| 27 | `maj5_submodular_closure_mono` | For 16 times the size of B at most the expansion cutoff, every subset A of the footprint of B has closure contained in the closure of B. |
| 28 | `maj5_graded_groebner_LM_stability` | A leading relation on the footprint survives removal of at most half the cutoff in extra pins disjoint from the closure. |
| 29 | `exists_expanding_maj5_spec` | For m ≥ 5 and C s ≤ m, a five-uniform system on m variables with m+1 pins has 4 times the neighbor count at least 15 times the pin count up to size s. Here C = (4·24^5)^4. |
| 30 | `maj5_zmod2_syzygy_and_pc_omega_m` | For every target on such an expander and 16(D+5) ≤ s there is a normalized binary dual killing all pin shifts by monomials of size ≤ D. Both a static degree-D certificate and a dynamic degree-D PC refutation are impossible. |
| 31 | `stretching_maj5_lower` | When m ≥ 5 and 16C(D+5) ≤ m there exists such a system with a target outside its image and both lower bounds. This gives linear degree for all sufficiently large m. |
| 32 | `four_bit_immunity_ceiling` | Every eight-point subset of the four-bit cube has a nonzero vanishing polynomial of degree ≤ 2, the balanced four-bit immunity ceiling. |
| 33 | `gold4_immunity_two` | On each fiber of x₀+x₁+x₂x₃ there is a nonzero quadratic and there is no nonzero affine annihilator. |

## Scope and corrections to the exploration

* Rows 1–10 use a semantic model like the imported functional roABP results. `ExtCut` takes border factor rank of the matrix of coefficients in the gate exponents. `ExtOrder` requires such a witness at each prefix of the chosen original-bit order. Arbitrary coefficient affine factors split by side, and either gate-read side is allowed. The Lean interface starts at these cuts and at an IPS identity after specialization. Compilation from a syntactic circuit description is outside the interface. The general power bound `W(d+1)^(2t)` assumes a pure product of two split forms (`Mixed`) and is **false** if an arbitrary independent affine summand is added to the gate: over `𝔽₃` with `W = t = 1`, `d = 2`, `z = (a₀ + b₀)(a₁ + b₁) + a₂ + b₂`, and `C(z) = z²`, the `10 × 10` matrix indexed by triples in `{0, 1, 2}³` with coordinate sum at most `2` has determinant `1 (mod 3)`, hence rank `10 > 9 = (d + 1)²` (and each ternary coordinate embeds in two Boolean inputs). Lean's `Mixed` hypothesis excludes this case; the original Stage 1 exploration files are retained unchanged for provenance.
* Rows 4–7 assume the indicated functional identity, injective first and second encodings, and nonvanishing curve cubic at the target abscissa. S₄ also needs a frozen third input with nonvanishing cubic. Rows 8–10 concern only the reciprocal matrix S₅(x,c,z,R,R)⁻¹ with a nonzero denominator throughout. They require characteristic different from two and nonvanishing cubic at c, R and the doubled abscissa. These results address the stated bounded extensions in open problem 8. They leave unrestricted auxiliary proof systems open.
* Row 11 assumes border rank ≤ W at every constant gate assignment. In the binary case b=2 the per-side guarantee is 4^(−t). The area bound from this proof is 16^(−t). A joint 4^(−t) bound is false even for one gate on three selected two-bit labels per side. The equality indicator is the product of the two affine equality tests and its largest constant rectangle has area 2/9. An additional independent additive label would cost another factor of b per side in the pigeonhole proof.
* Rows 12–17 use a ring map preserving scalar constants, sending each source generator to a depth-Δ value and each starting equation to a base equation or zero. Extension Boolean equations are covered when their images vanish. Variable multiplication uses a premise of degree ≤ D−1. The compiled proof is in Ben Carman’s mixed-radix `TotalDegPC`. The numerical PC results require binary radices, zero constant remainders and all nonzero encoding weights. They allow arbitrary shifts and target abscissae.
* Row 21 uses the vanishing-subspace definition of slice rank. The proof draft gives its finite-dimensional equivalence to the usual slice decomposition. The formal result concerns slice rank of individual tensors. No assertion about general CP rank, tensor powers, circuit degeneration or the hypotheses of an external price theorem follows from this comparison alone.
* Rows 25–26 use the imported unbalanced mod-3 printer, a regular degree-three graph with n ≥ 2 and the stated edge expansion. The original and lifted targets are zero. `GateLift` checks equality of the old pins and vanishing of extra pins upon specialization. Row 25 preserves degree on each restricted branch and pays for the union of direct inputs when gluing. The odd split is independent of this proof. Three separately s-sparse forms can touch 3s bits. Row 26 covers such sequential quadratic gates directly. Dense parity cuts remain open. A cut may discard assignments, whereas a gate defines a value on every assignment.
* MAJ₅ is quartic over the binary field. The existing `SyzygyDegDCert` takes a quadratic printer and charges two. `MajSyzygyDegDCert` uses the same Boolean ring and charges four. Row 30 proves an even stronger shift obstruction. The literal `Goldreich4Spec` problem at k=4, AI=2 remains open, including Blueprint 4 leaf 4B. The immunity ceiling explains a limitation of the proposed proof approach. A first-moment estimate by itself cannot establish nonexistence of other expanders.

The [verifier](verify_track47.py) recompiles the five modules, checks the transcript and runs independent exact finite tests. The original exploration files are retained unchanged.
