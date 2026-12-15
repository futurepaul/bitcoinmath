# Track 81 | Four-input avoidance and homogeneous tests

The entry point is [Track81.lean](../../../RhoFloor/Frontier/Track81.lean), theorem `RhoFloor.Track81.track81_master_capstone`. It conjoins all 152 public component statements, with their original quantifiers. The [proof draft](PROOF_DRAFT.md) explains the constructions. The [status report](TRACK81_LEAN_STATUS.md) gives exact build commands, counts and checks. The appendix below gives the complete types as printed by Lean, including the hypotheses of the helper theorems.

## What the bounds cover

Write \(m=|I|\) for input wires and \(N\) for output coordinates. A cube is a function to `Bool`, \(z_i=(-1)^{x_i}\), and `table n x` reads bit \(x_0+2x_1+4x_2+8x_3\) of \(n\). `Avoid G` means \(\exists y\,\forall x,\ G(x)\ne y\). A pair of output cubes is a single target with two ordered blocks. A quadratic is a list of rational multiples of products of two spins, with `none` denoting the constant 1. Its cost sums absolute coefficients before collecting like terms.

| Result | Exact domain and size condition |
| --- | --- |
| Worst-case pure rational avoidance, `universal_kikuchi` | Any mixture of tables \(<65536\), any four wire selections per gate, repetitions allowed. For a natural \(R\ge1\), require \(m+1\le R^{16}\) and \(N\ge19495m+19494+256(400000000)^3R^{27}\). |
| Variable power, `adaptive_kikuchi` | Same tables and wiring. Put \(p=2^{k+1}\), \(T=4p(400000000)^3\), \(M=m+1\). Require \(45M^2<2^p,\ TM\le n,\ 2T^2M^3\le n^2,\ N\ge19495m+19494+n\) with natural \(n,k\). |
| Seven single-pin representatives, `paired_pins` and `seven_paired` | Fix a single predicate, a distinguished slot and certificate with margin one, cost at most natural \(L\ge1\), and offset \(c z_k\). Require \(N=2|J|\ge108L^2(m+1)\). Each pair uses the same distinguished wire with opposite input mask bits. Other signed slots are unrestricted. The seven use \(L=14\). |
| Six unsigned cases, `bounded_ratio` and `six_unsigned` | Same ordered block size, positive rational \(\Lambda\), rational \(L\ge1\), unit positive pin coefficient, no masks. Require \(|J|\ge(864\cdot2L\Lambda)^2(m+1)\). For each wire, total slot multiplicity in both blocks is at most \(\Lambda\) times distinguished-slot multiplicity. The six use \(L=14\). |
| Eleven linear-offset representatives, `eleven_weighted` | Each gate may use a different finite-tier core record, arbitrary signed wiring, and supplied rational \(0\le w_j\le W,\ W\ge1,\ \sum w_j=N\). The weighted offsets must cancel identically on every input. Require \(N\ge(864\cdot14W)^2(m+1)\). |
| Colliding ordered pairs, `birthday_avoid` | Fixed predicate `0x1ee1` (`goldGate`, slots `0, 1` nonlinear and ordered slots `2, 3` linear) on a nonempty input type. For \(N=2n,\ k\ge2646(m+1),\ n\ge4k,\ n^2\ge80km^2\), arbitrary slots `0, 1` (`a, b`) and arbitrary first half (`u`) of the ordered linear-pair slots `2, 3`, the second half (`v`) is drawn independently and uniformly from \(I^2\). Failure probability is at most \((1+r^2)^{-n}\) for the rational \(r\) specified in the appendix. |

With the least allowed \(R\), the first construction uses \(O((m+1)^{27/16})\) outputs and fixed power 32. It uses exact comparisons of rational walk sums. For the second construction, the least eligible power gives \(O((m+1)^{3/2}\log(m+2))\) outputs. Direct expansion at that growing power has a quasipolynomial work bound. The polynomial-work interpretation here applies to the fixed-power construction. Lean proves the rational descent and avoidance propositions. No bit-complexity theorem or executable extraction is claimed. The inverse-power barrier and its exact numerical schedule in 11B are replaced by this trace argument.

The three linear percentages count eligible truth tables under their respective hypotheses. They add the indicated orbits to the 193 covered by Track 73. They give no unrestricted linear bound for arbitrary mixtures of the two groups. Signed and unsigned refer to the wiring of the displayed representative. In particular an input-negated NPN variant can change which fixed pin polarity is required.

| Added records | Orbits including Track 73 | Tables including Track 73 | Fraction |
| --- | ---: | ---: | ---: |
| Six unit pins | 199 | 60,320 | 92.04% |
| Seven single pins | 200 | 60,448 | 92.24% |
| All eleven with weighted cancellation | 204 | 61,472 | 93.80% |

## Census and the dual law

The atlas partitions 65,536 tables into 222 NPN orbits. UAC or a quadratic threshold covers 193 orbits and 58,944 tables. The 29 survivors contain 6,592 tables. The 65 orbits with a nonzero degree-one annihilator on a fiber account for 10,584 tables and are all covered. This convention includes constants, whose minimum degree is zero if constant annihilators are allowed. On each survivor a quadratic annihilator exists and no affine one does. Both fibers span, and joining two such fibers at a single slot preserves affine span in the seven remaining coordinates. The two lists of quadratic annihilator counts on the oriented representatives lie in \(\{1,2,4,8\}\) and \(\{8,16,32,64\}\), including the zero polynomial.

For the AL16 degree convention \(\deg A\le e,\ \deg B<e,\ A=PB,\ B\ne0\) in the Boolean ring, the exceptional representatives are `0x1681`, `0x168b` and `0x19e1`. They account for 512 tables of degree three in this convention. The remaining 6,080 have degree two. The explicit parity faces for `0x1683` and `0x16ad` resolve the earlier misclassification.

For all four-input tables outside degree-two threshold, `universal_beta` gives the exact alternatives. A dual is a positive normalized rational functional annihilating the signed degree-at-most-two characters, with every singleton bias bounded in absolute value by \(t\ge0\). A primal has \( (-1)^P Q+L\ge1\), \(L\) linear without a constant, and cost \(b=\|L\|_1\). At positive optimum \(b_{\min}=1/t_{\min}\ge1\), both optima attained. A zero-radius dual rules out **every** finite primal. The latter case is treated separately from division. The impossibility of cost below one holds for arbitrary input types under the non-threshold hypothesis.

| Survivor class | Orbits | Tables | Certificate |
| --- | ---: | ---: | --- |
| Uniform singletons | 18 | 4,064 | Zero-radius dual |
| Unit pin | 6 | 1,376 | \(b=1,t=1\) |
| Larger offset | 5 | 1,152 | \(b=3,t=1/3\), including `0x1689` and four multi-pin records |

Every survivor has a centered quadratic offset, with \(Q\) cost at most 14. The supplied offset costs 1, 3 and 5 occur on 13, 15 and 1 orbits. Centering means distinct slots in each term, hence mean zero under independent uniform inputs. Identifying slots can change this mean. The Markov theorem concerns forests built by disjoint union and gluing a single shared vertex at a time. Each leaf needs a zero-radius dual. The two output patterns have matching moments through order two, precluding a quadratic separator with opposite unit margins. The split-code and tier-three statements describe restrictions of this certificate method. They impose no complexity lower bound on other algorithms.

## Cycles, resilience and product zeros

All 29 cubic certificates have total cost at most 7 and cubic part at most 3. With \(s_t=(-1)^{\mathrm{table}(t,x)}\), the checked identities are

\[
2s_{\mathtt{1be4}}=z_1z_3+z_2z_3+z_0z_1z_3-z_0z_2z_3,\qquad
s_{\mathtt{1be4}}(z_1z_3+z_2z_3)-z_1z_2=1,\qquad
2s_{\mathtt{1ee1}}z_2z_3+z_0+z_1+z_0z_1=1.
\]

With the precise shared slots of `two_cycles`, the first cycle predicate `bentTwo` (from `0x1ee1`) reduces to the XOR of two ANDs with a cost-seven quadratic certificate, and the second cycle predicate `twist` (from `0x1be4`) has threshold degree three. For \(B_L\), the XOR of \(L\) disjoint two-bit ANDs, the degree is exactly \(L\). For \(L\ge2\), the cycle-count requirement \((m^3)^L\le(N^2)^L\) is equivalent to \(m^3\le N^2\). The premise models the stated spectral counting argument. Threshold degree alone does not imply a general lower bound on one-sided avoidance.

The nonlinear Siegenthaler check uses strength \(t+1\) for balanced tables and zero otherwise. It gives \(d+t\le3\) in the balanced nonlinear case. There are no nonlinear 2-resilient predicates. The only nonlinear 1-resilient representatives are `0x17e8` and `0x1bd8` in the quadratic class, and `0x1be4` and `0x1ee1` in the survivors. The AIK examples use NPN orbit names. In low-bit-first order the direct tables of AND of the first three bits XOR the fourth, AND of the first two XOR the fourth, and parity of the first three are `0x7f80`, `0x7788` and `0x9696`. Their representatives `0x01fe`, `0x03fc` and `0x3cc3` are all covered.

For a product law with spin means \(z_i\) strictly inside the cube, `ProductZero` uses the vanishing conditional face biases for each choice of two fixed coordinates. These cylinder indicators span the degree-at-most-two tests. The only nonlinear representative passing the necessary face comparison is `0x1ee1`, of size 48 (0.0732%). Its face equations are equivalent to \((1+z_0)(1+z_1)=2,\ z_2=z_3=0\). An interior rational witness is \((1/3,1/2,0,0)\). The closed-cube bound for `0x1be4` is
\[
(1+z_1z_2)^2+\big((z_1-z_2)+z_0(z_1+z_2)\big)^2\ge4/5.
\]
The face and floor results hold over linearly ordered fields. They quantify over representatives, with coordinate relabeling, sign changes and output complementation preserving the product-zero question.

## Homogeneous one-sided test

The first exact de Casteljau check handles \(29\cdot16=464\) variants. At each parameter in \([0,1]\), either the special offset excess or the absolute value of a constant or singleton moment is at least \(1/294\). A second check uses the eleven degree-at-most-two moments on \(220\cdot16=3520\) variants. The two omitted affine orbits have ten tables altogether and use image membership.

`all_demibits` covers **every** table \(n<65536\) on nonempty finite wire and output types. It chooses a coordinate permutation for a bipartite Gram test, or exact image membership only in a parity class. `accepts` denotes evidence for membership. For independent uniform ordered wire draws **with replacement** and one common predicate, the chance that even one input is missed is at most
\[
2^m/(1+10^{-8})^N.
\]
For every fixed wiring, the fraction of uniform outputs accepted is at most
\[
11\cdot 2^{2(m+1)}/(1+10^{-18})^N.
\]
Both bounds are exact rational inequalities after multiplying through by sample-space sizes. For example, \(N\ge10^{18}(4m+8)\) makes both exponentially small by `linear_tail`. On any wiring with no miss, the complementary decision certifies a nonimage string with one-sided error zero on the image. This is the sense of the 100% homogeneous claim.

The formal decision compares rational Gram values with \(N/800\). The proof separates a sign witness of value at least \(N/600\) from a relaxation bounded by \(N/1000\) on good samples. This gap supports approximate semidefinite optimization. A polynomial-time SDP implementation and its runtime proof are outside the Lean development. Independent uniformly signed literal sampling follows by taking the wire alphabet to be literals and restricting assignments to consistent complementary pairs, at the cost of using \(2m\) in the bounds. The Lean probability count uses independent draws. The regular and degree-pruned distributions mentioned in the blueprints require separate sampling arguments.

## Complete public statement inventory

Lean printed these types in the order used by the capstone. The open namespaces are `RhoFloor`, `RhoFloor.Track81`, `RhoFloor.Track73` and `RhoFloor.Track73.Atlas`. The capstone itself has exactly their right-associated conjunction as its type, as checked by the audit. Definitions appearing in the types retain their meanings in the linked umbrella imports.

```text
@seven_paired : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J],
  ∀ r ∈ core,
    singlePin r = true →
      ∃ k,
        ∀ (w v : J → Fin 4 → I) (z t : J → Four),
          (∀ (j : J), w j k = v j k ∧ z j k ≠ t j k) →
            108 * 14 ^ 2 * (Fintype.card I + 1) ≤ 2 * Fintype.card J →
              Avoid fun x => (fun j => table r.t (wires (w j) (z j) x), fun j => table r.t (wires (v j) (t j) x))
@six_unsigned : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq I],
  ∀ r ∈ core,
    r.tier = 1 →
      ∃ k,
        ∀ (w v : J → Fin 4 → I) (Λ : ℚ),
          0 < Λ →
            (∀ (i : I), uses w i + uses v i ≤ Λ * (pins w k i + pins v k i)) →
              (864 * (2 * 14) * Λ) ^ 2 * (↑(Fintype.card I) + 1) ≤ ↑(Fintype.card J) →
                Avoid fun x => (fun j => table r.t (x ∘ w j), fun j => table r.t (x ∘ v j))
@split_code : ∀ {I J : Type},
  ∀ r ∈ core,
    singlePin r = true →
      ∃ k,
        ∀ (w : J → Fin 4 → I) (x : Cube I),
          (∀ (j : J), x (w j k) = false) →
            ∀ (j : J), table r.t (x ∘ w j) = (r.t.testBit 0 ^^ table (character 15) (x ∘ w j))
@tier_three_bound : ∀ {I J : Type} [inst : Fintype J] (G : Cube I → Cube J) (q : J → Poly I) (p : Cube I → J → ℚ),
  (∀ (x : Cube I) (j : J), 1 ≤ sign (G x j) * evalQ (q j) x + 3 * (1 - 2 * p x j)) →
    ∀ (x : Cube I),
      -2 * ↑(Fintype.card J) + 6 * ∑ j, p x j ≤ ∑ j, sign (G x j) * evalQ (q j) x ∧
        (-2 * ↑(Fintype.card J) + 6 * ∑ j, p x j ≤ 0 ↔ ∑ j, p x j ≤ ↑(Fintype.card J) / 3)
@eleven_weighted : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (r : J → Record),
  (∀ (j : J), r j ∈ core) →
    (∀ (j : J), (r j).tier ≠ 0) →
      ∀ (v : J → Fin 4 → I) (z : J → Four) (w : J → ℚ) {W : ℚ},
        1 ≤ W →
          (∀ (j : J), 0 ≤ w j ∧ w j ≤ W) →
            ∑ j, w j = ↑(Fintype.card J) →
              (∀ (x : Cube I), ∑ j, w j * evalQ (Track81.decode (r j).den (r j).a) (wires (v j) (z j) x) = 0) →
                (864 * (14 * W)) ^ 2 * (↑(Fintype.card I) + 1) ≤ ↑(Fintype.card J) →
                  (∀ (j : J), IsLin (Track81.decode (r j).den (r j).a)) ∧
                    Avoid fun x j => table (r j).t (wires (v j) (z j) x)
forced_pin : ∀ (f : Four → Bool) (q : Poly (Fin 4)) (k : Fin 4),
  (∀ (x : Four), 1 ≤ sign (f x) * evalQ q x + sign (x k)) → ∀ {d : Law Four} {t : ℚ}, Dual f d t → d.e (spins k) = 1
@lift_eval : ∀ {I α : Type} (w : α → I) (q : Poly α) (x : Cube I),
  evalQ (liftQ w q) x = evalQ q (x ∘ w) ∧ cost (liftQ w q) = cost q
@scale_cost : ∀ {I : Type} (c : ℚ) (p : Poly I), cost (scaleQ c p) = |c| * cost p
@add_poly : ∀ {I : Type} (p q : Poly I),
  cost (p ++ q) = cost p + cost q ∧ ∀ (x : Cube I), evalQ (p ++ q) x = evalQ p x + evalQ q x
@opposite_avoid : ∀ {J I X : Type} [inst : Fintype J] [inst_1 : Fintype I] (f g : X → Cube J) (u : X → Cube I)
  (p q : J → Poly I) (a : X → J → ℚ) {L : ℕ},
  1 ≤ L →
    (∀ (j : J), cost (p j) ≤ ↑L ∧ cost (q j) ≤ ↑L) →
      (∀ (x : X) (j : J), 1 ≤ sign (f x j) * evalQ (p j) (u x) + a x j) →
        (∀ (x : X) (j : J), 1 ≤ sign (g x j) * evalQ (q j) (u x) - a x j) →
          108 * L ^ 2 * (Fintype.card I + 1) ≤ 2 * Fintype.card J → Avoid fun x => (f x, g x)
@signing_budget : ∀ {J I : Type} [inst : Fintype J] [inst_1 : Fintype I] (q : J → Poly I) {L Λ : ℚ},
  1 ≤ L →
    0 < Λ →
      (∀ (j : J), cost (q j) ≤ L) →
        (864 * L * Λ) ^ 2 * (↑(Fintype.card I) + 1) ≤ ↑(Fintype.card J) →
          ∃ s, ∀ (x : Cube I), Λ * ∑ j, sign (s j) * evalQ (q j) x < ↑(Fintype.card J)
@weighted_avoid : ∀ {J I X : Type} [inst : Fintype J] [inst_1 : Fintype I] (G : X → Cube J) (u : X → Cube I)
  (q : J → Poly I) (w : J → ℚ) (a : X → J → ℚ) {L : ℚ},
  1 ≤ L →
    (∀ (j : J), 0 ≤ w j) →
      ∑ j, w j = ↑(Fintype.card J) →
        (∀ (j : J), w j * cost (q j) ≤ L) →
          (∀ (x : X) (j : J), 1 ≤ sign (G x j) * evalQ (q j) (u x) + a x j) →
            (∀ (x : X), ∑ j, w j * a x j = 0) →
              (864 * L * 1) ^ 2 * (↑(Fintype.card I) + 1) ≤ ↑(Fintype.card J) → Avoid G
@Polygon.casteljau : ∀ {K : Type} [inst : Field K] (p : Polygon) (t : K),
  p.left.atPoint (2 * t) = 16 * p.atPoint t ∧
    p.right.atPoint (2 * t - 1) = 16 * p.atPoint t ∧ p.flip.atPoint t = -p.atPoint t
@Polygon.hull : ∀ {K : Type} [inst : Field K] [inst_1 : LinearOrder K] [IsStrictOrderedRing K] (p : Polygon) (n : ℤ),
  p.above n = true → ∀ {t : K}, 0 ≤ t → t ≤ 1 → ↑n ≤ 294 * p.atPoint t
@subdivision_sound : ∀ {K : Type} [inst : Field K] [inst_1 : LinearOrder K] [IsStrictOrderedRing K] (d : ℕ) (n : ℤ)
  (ps : List Polygon), subdivide d n ps = true → ∀ {t : K}, 0 ≤ t → t ≤ 1 → ∃ p ∈ ps, ↑n ≤ 294 * p.atPoint t
bernstein_census : survivors.length * points.length = 464 ∧ (survivors.all fun r => homogeneous r.rep) = true
@channel_floor : ∀ {K : Type} [inst : Field K] [inst_1 : LinearOrder K] [IsStrictOrderedRing K],
  ∀ u ∈ survivors,
    ∀ r < 16,
      ∀ {t : K},
        0 ≤ t →
          t ≤ 1 →
            1 / 294 ≤ (excess u.rep r).atPoint t / 12 ∨
              ∃ c ∈ linear, 1 / 294 ≤ |(controls (negateInputs u.rep r ^^^ c)).atPoint t / 12|
@disjoint_pairs : ∀ {J A : Type} [inst : DecidableEq A] (f : J → A) (k : ℕ) (S : Finset J),
  (Finset.image f S).card + 2 * k ≤ S.card → Matching S f k
@birthday_tail : ∀ {J A : Type} [inst : DecidableEq A] [Nonempty A] [inst_2 : Fintype J] [inst_3 : DecidableEq J]
  [inst_4 : Fintype A] (u : J → A) (k : ℕ) (r : ℚ),
  0 < r →
    r ≤ 1 / 4 →
      20 * r * ↑(Fintype.card A) + 2 * ↑k ≤ ↑(Fintype.card J) →
        2 * ↑k ≤ 10 * r * ↑(Fintype.card J) →
          ↑(Finset.filter (rare u k) Finset.univ).card * (1 + r ^ 2) ^ Fintype.card J ≤
            ↑(Fintype.card A) ^ Fintype.card J
@collapse_avoid : ∀ {J I : Type} [inst : Fintype J] [inst_1 : Fintype I] [inst_2 : DecidableEq I] (a b : J → I)
  (f : J → I × I) (k : ℕ),
  2646 * (Fintype.card I + 1) ≤ k → (Finset.image f Finset.univ).card + 2 * k ≤ Fintype.card J → Avoid (goldGate a b f)
birthday_scale : ∀ (m n k : ℚ),
  0 < k → 4 * k ≤ n → 80 * k * m ^ 2 ≤ n ^ 2 → ∃ r, 0 < r ∧ r ≤ 1 / 4 ∧ 20 * r * m ^ 2 + 2 * k ≤ n ∧ 2 * k ≤ 10 * r * n
@birthday_avoid : ∀ {J I : Type} [inst : Fintype J] [inst_1 : DecidableEq J] [inst_2 : Fintype I]
  [inst_3 : DecidableEq I] [Nonempty I] (a b : J ⊕ J → I) (u : J → I × I) (k : ℕ),
  2646 * (Fintype.card I + 1) ≤ k →
    4 * k ≤ Fintype.card J →
      80 * k * Fintype.card I ^ 2 ≤ Fintype.card J ^ 2 →
        ∃ r,
          0 < r ∧
            r ≤ 1 / 4 ∧
              2 * ↑k ≤ 10 * r * ↑(Fintype.card J) ∧
                ↑(Finset.filter (rare u k) Finset.univ).card * (1 + r ^ 2) ^ Fintype.card J ≤
                    ↑(Fintype.card (I × I)) ^ Fintype.card J ∧
                  ∀ (v : J → I × I), ¬rare u k v → Avoid (goldGate a b (Sum.elim u v))
atlas_partition : (∀ t < 65536, (List.filter (fun r => (orbit r.rep).testBit t) rows).length = 1) ∧
  (∀ t < 65536, ∃ r ∈ rows, NPN (table r.rep) (table t)) ∧
    sizes rows = true ∧
      (tally rows fun x => true) = (222, 65536) ∧
        tally rows Row.covered = (193, 58944) ∧ tally rows Row.hard = (29, 6592)
ai_census : (tally rows fun r => aiOne r.rep) = (65, 10584) ∧ (rows.all fun r => !aiOne r.rep || r.covered) = true
immunity_and_fractions : List.map Prod.fst witnesses = List.map Row.rep survivors ∧
  (witnesses.all fun w => exactDegrees w.1 w.2.1 w.2.2) = true ∧
    (tally survivors fun r => threeExceptional.contains r.rep) = (3, 512) ∧
      (tally survivors fun r => shortFraction r.rep) = (26, 6080) ∧
        parityFace 5763 (character 9) = true ∧ parityFace 5805 (character 2 ^^^ 65535) = true
cubic_cost : (survivors.all fun r =>
    primal r && r.coeff.length == 15 && decide ((List.map Int.natAbs (List.drop 11 r.coeff)).sum ≤ 3 * r.den)) =
  true
siegenthaler : (rows.all fun r => decide (degree r.rep ≤ 1) || decide (degree r.rep + strength r.rep ≤ 4)) = true ∧
  (tally rows fun r => resilient r.rep) = (7, 222) ∧
    (tally rows fun r => resilient r.rep && decide (degree r.rep > 1) && r.quad) = (2, 56) ∧
      (tally rows fun r => resilient r.rep && r.hard) = (2, 144) ∧
        List.map Row.rep (List.filter (fun r => resilient r.rep && decide (degree r.rep > 1)) rows) =
          [6120, 7128, 7140, 7905]
aik_membership : List.map (fun r => (r.rep, r.quad, uac r.rep, r.hard))
      (List.filter (fun r => [510, 1020, 15555].contains r.rep) rows) =
    [(510, true, false, false), (1020, true, false, false), (15555, false, true, false)] ∧
  (orbit 510).testBit 32640 = true ∧ (orbit 1020).testBit 30600 = true ∧ (orbit 15555).testBit 38550 = true
@cross_load : ∀ {I J : Type} [inst : DecidableEq J] [inst_1 : DecidableEq I] [inst_2 : Fintype J] (a b : J → I)
  (w : J → ℚ) (k : I → ℚ) {K τ : ℚ},
  (∀ (v : I), K ≤ k v) →
    0 < K →
      0 < τ →
        (∀ (i : J), |w i| ≤ 1) →
          (∀ (i : J), w i ≠ 0 → deg (joint a b) (a i, b i) ≤ τ) →
            ∀ (v : I × I) (i : J),
              (pile (pairMap b) v fun e => if i ∈ (doubles J).lab e then |crossWeight a w k e| else 0) ≤ τ / K + τ / K
@cross_volume : ∀ {I J : Type} [inst : DecidableEq J] [inst_1 : DecidableEq I] [inst_2 : Fintype J] (a : J → I)
  (w : J → ℚ) (k : I → ℚ),
  (∀ (v : I), deg a v ≤ k v) →
    (∀ (v : I), 0 < k v) → (∀ (i : J), |w i| ≤ 1) → ∑ e, |crossWeight a w k e| ≤ ↑(Fintype.card J)
@survivor_wiring : ∀ {I : Type},
  ∀ r ∈ rows,
    r.hard = true → ∀ {f : Four → Bool}, NPN (table r.rep) f → ∀ (w : Fin 4 → I), Wiring (fun x => f (x ∘ w)) augment
@simultaneous : ∀ {I J X : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (g : Scale ↑(Fintype.card I) ↑(Fintype.card J)),
  45 * g.budget < tol ^ g.power → ∀ (G : X → Cube J) (u : X → Cube I), (∀ (i : J), Wiring (fun x => G x i) u) → Avoid G
core_identities : ∀ (x : Four),
  have z := fun i => sign (x i);
  2 * sign (table 7140 x) = z 1 * z 3 + z 2 * z 3 + z 0 * z 1 * z 3 - z 0 * z 2 * z 3 ∧
    sign (table 7140 x) * (z 1 * z 3 + z 2 * z 3) - z 1 * z 2 = 1 ∧
      sign (table 7905 x) * (2 * z 2 * z 3) + (z 0 + z 1 + z 0 * z 1) = 1
core_boolean : ∀ (x : Four),
  table 7905 x = (!x 0 && !x 1 ^^ x 2 ^^ x 3) ∧ table 7140 x = (x 1 ^^ x 0 && (x 1 ^^ x 2) ^^ x 3)
subspace_xor : ∀ (a b c : Bool), table 7140 ![a, b, !b, c] = (a ^^ b ^^ c) ∧ table 7905 ![a, a, b, c] = !(a ^^ b ^^ c)
bent_certificate : cost bentQ = 7 ∧ ∀ (x : Four), 1 ≤ sign (bentTwo x) * evalQ bentQ x
two_cycles : ∀ (x : Cube (Fin 5)) (u v : Bool),
  (table 7905 ![!x 1, !x 2, u, v] ^^ table 7905 ![!x 3, !x 4, u, v]) = bentTwo ![x 1, x 2, x 3, x 4] ∧
    (table 7140 ![x 1, x 0, x 2, v] ^^ table 7140 ![x 3, x 0, x 4, v]) = twist x
twist_degree : (∀ (x : Cube (Fin 5)), 1 ≤ sign (twist x) * twistQ x) ∧ ¬DegreeTwo twist
@bent_avoid : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (G H : Cube I → Cube J) (w : J → Fin 4 → I),
  (∀ (x : Cube I) (j : J), (G x j ^^ H x j) = bentTwo (x ∘ w j)) →
    2646 * (Fintype.card I + 1) ≤ Fintype.card J → Avoid fun x => (G x, H x)
decode_cost : ∀ (d : ℕ) (p : Raw), cost (Track81.decode d p) = ↑(mass p) / ↑d
decode_offset : ∀ (r : Record),
  primalOK r = true →
    Offset (table r.t) (Track81.decode r.den r.q) (Track81.decode r.den r.a) ∧
      cost (Track81.decode r.den r.q) ≤ 14 ∧ Centered (Track81.decode r.den r.a)
decoded_is_linear : ∀ (r : Record), linearOK r = true → IsLin (Track81.decode r.den r.a)
decode_linear : ∀ (r : Record), linearOK r = true → primalOK r = true → Primal (table r.t) ↑r.tier
decode_dual : ∀ (r : Record), dualOK r = true → ∃ d, Dual (table r.t) d (radius r.tier)
exact_law : ∀ r ∈ records,
  (r.tier = 0 ∧ (∃ d, Dual (table r.t) d 0) ∧ ∀ (b : ℚ), ¬Primal (table r.t) b) ∨
    Optimum (table r.t) (↑r.tier) (radius r.tier)
@all_demibits : ∀ {M J : Type} [inst : Fintype M] [inst_1 : DecidableEq M] [inst_2 : Fintype J] [inst_3 : DecidableEq J]
  [Nonempty M],
  ∀ n < 65536,
    0 < Fintype.card J →
      ∃ π,
        (π = none → ParityClass (table n)) ∧
          ↑(Finset.filter (misses n π) Finset.univ).card * (1 + (1 / 10000) ^ 2) ^ Fintype.card J ≤
              ↑(Fintype.card (Cube M)) * ↑(Fintype.card (Fin 4 → M)) ^ Fintype.card J ∧
            ∀ (w : J → Fin 4 → M),
              ↑(Finset.filter (accepts n π w) Finset.univ).card * (1 + (1 / 1000000000) ^ 2) ^ Fintype.card J ≤
                11 * (2 ^ (Fintype.card M + 1) * 2 ^ (Fintype.card M + 1)) * 2 ^ Fintype.card J
@dominant_pd : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (R : Mat I),
  Matrix.IsHermitian R → Dominant R → Matrix.PosDef R
@congruence_gershgorin : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (U R : Mat I),
  Matrix.det U = 1 →
    Matrix.IsHermitian R → Dominant (U * R * Matrix.transpose U) → (U * R * Matrix.transpose U).PosDef ∧ Matrix.PosDef R
@value_bound : ∀ {α : Type} (a : Terms α) (v : Vec α), (∀ (i : α), v i ^ 2 = 1) → |value a v| ≤ cost a
@no_small_offset : ∀ {α : Type} {f : Cube α → Bool}, ¬DegreeTwo f → ∀ {q a : Poly α}, Offset f q a → 1 ≤ cost a
@dual_annihilation : ∀ {α : Type} {f : Cube α → Bool} {d : Law (Cube α)} {t : ℚ},
  Dual f d t → ∀ (q : Poly α), (d.e fun x => sign (f x) * evalQ q x) = 0
@weak_duality : ∀ {α : Type} {f : Cube α → Bool} {d : Law (Cube α)} {b t : ℚ}, Primal f b → Dual f d t → 1 ≤ b * t
@matching_bounds : ∀ {α : Type} {f : Cube α → Bool} {d : Law (Cube α)} {b t : ℚ},
  Primal f b → Dual f d t → 1 ≤ b → b * t = 1 → Optimum f b t
@zero_bias_barrier : ∀ {α : Type} {f : Cube α → Bool} {d : Law (Cube α)}, Dual f d 0 → ∀ (b : ℚ), ¬Primal f b
@uniform_pair_barrier : ∀ {α : Type} {f : Cube α → Bool} {d : Law (Cube α)},
  Dual f d 0 → (∀ (i j : Option α), i ≠ j → d.e (prodSpin i j) = 0) → ∀ {q a : Poly α}, Centered a → ¬Offset f q a
all_eleven : (tally rows fun r => notParity r.rep) = (220, 65526) ∧ batch rows = true
moment_floor : ∀ u ∈ rows,
  notParity u.rep = true →
    ∀ r < 16,
      ∀ {t : ℚ}, 0 ≤ t → t ≤ 1 → ∃ c ∈ quadratic, 1 / 294 ≤ |(controls (negateInputs u.rep r ^^^ c)).atPoint t / 12|
face_census : List.map (fun r => (r.rep, r.size, degree r.rep)) (List.filter (fun r => Track81.consistent r.rep) rows) =
  [(7905, 48, 2), (15555, 8, 1), (27030, 2, 1)]
@disjoint_faces : ∀ {K : Type} [inst : Field K] [inst_1 : LinearOrder K] [IsStrictOrderedRing K] (t : ℕ)
  (z : Fin 4 → K), (∀ (i : Fin 4), |z i| < 1) → ProductZero t z → Track81.consistent t = true
@unique_nonlinear : ∀ {K : Type} [inst : Field K] [inst_1 : LinearOrder K] [IsStrictOrderedRing K],
  ∀ r ∈ rows,
    1 < degree r.rep → ∀ (z : Fin 4 → K), (∀ (i : Fin 4), |z i| < 1) → ProductZero r.rep z → r.rep = 7905 ∧ r.size = 48
@goldreich_hyperbola : ∀ {K : Type} [inst : Field K] [inst_1 : LinearOrder K] [IsStrictOrderedRing K] (z : Fin 4 → K),
  (1 + z 0) * (1 + z 1) = 2 → z 2 = 0 → z 3 = 0 → ProductZero 7905 z
hyperbola_example : ∃ z, (∀ (i : Fin 4), |z i| < 1) ∧ ProductZero 7905 z
@mux_floor : ∀ {K : Type} [inst : Field K] [inst_1 : LinearOrder K] [IsStrictOrderedRing K] (x y z : K),
  |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → (1 + y * z) ^ 2 + (y - z + x * (y + z)) ^ 2 ≥ 4 / 5
@hyperbola_iff : ∀ {K : Type} [inst : Field K] [inst_1 : LinearOrder K] [IsStrictOrderedRing K] (z : Fin 4 → K),
  ProductZero 7905 z ↔ (1 + z 0) * (1 + z 1) = 2 ∧ z 2 = 0 ∧ z 3 = 0
@asymmetric : ∀ {f : Four → Bool} {d : Law Four} {t : ℚ},
  Dual f d t →
    ∀ (q r : Poly (Fin 4)) (p : ℚ),
      0 ≤ p →
        p ≤ 1 →
          (∀ (x : Four), f x = false → 1 ≤ evalQ q x) →
            (∀ (x : Four), f x = true → 1 ≤ evalQ r x) → ∃ x, 1 ≤ p * evalQ q x + (1 - p) * evalQ r x
full_fibers : (survivors.all fun r => spans r.rep) = true
fiber_extension : ∀ r ∈ survivors,
  ∀ (i : Fin 4) (y : Bool),
    ∀ a ∈ affines,
      ∀ (g : Bool → Bool), (∀ (x : Four), table r.rep x = y → table a x = g (x i)) → ∀ (x : Four), table a x = g (x i)
fiber_slot : ∀ r ∈ survivors, ∀ (i : Fin 4) (y b : Bool), ∃ x, table r.rep x = y ∧ x i = b
pair_span : ∀ (r u : Row),
  r ∈ survivors →
    u ∈ survivors →
      ∀ (i j : Fin 4) (y z : Bool) (a b : ℕ),
        a ∈ affines →
          b ∈ affines →
            (∀ (x w : Four), table r.rep x = y → table u.rep w = z → x i = w j → table a x = table b w) →
              ∀ (x w : Four), x i = w j → table a x = table b w
quadratic_counts : forms.length = 2048 ∧
  (forms.all fun p => decide (degree p ≤ 2)) = true ∧
    (survivors.all fun r =>
        [1, 2, 4, 8].contains (vanishCount (65535 ^^^ r.rep)) && [8, 16, 32, 64].contains (vanishCount r.rep)) =
      true
@markov_glue : ∀ {I K : Type} {d d' : Law (Cube I)} {e e' : Law (Cube K)},
  Matches d d' →
    ∀ (k : Matches e e') (i : Option I) (j : Option K), Matches (glue d e k.left i j) (glue d' e' k.right.left i j)
@forest_laws : ∀ {I : Type} {F G : Cube I → Prop}, Forest F G → ∃ d e, Supported d F ∧ Supported e G ∧ Matches d e
@tree_barrier : ∀ {I : Type} {F G : Cube I → Prop},
  Forest F G → ∀ (q : Poly I), (∀ (x : Cube I), F x → 1 ≤ evalQ q x) → (∀ (x : Cube I), G x → evalQ q x ≤ -1) → False
@supported_point : ∀ {X : Type} (d : Law X) {F : X → Prop}, Supported d F → ∃ x, F x
@matching_fiber : ∀ {I : Type} {t : ℚ} {f : Cube I → Bool} {d : Law (Cube I)},
  Dual f d t →
    ∀ (b : Bool), ∃ u, (Supported u fun x => f x = b) ∧ ∀ (i j : Option I), u.e (prodSpin i j) = d.e (prodSpin i j)
@link_pos : ∀ {I K : Type} (i : Option I) (j : Option K) (z : Cube I × Cube K), 0 ≤ link i j z
@link_mass : ∀ {I K : Type} (d : Law (Cube I)) (e : Law (Cube K)),
  Balanced e → ∀ (i : Option I) (j : Option K), (d.tensor e).e (link i j) = 1
@glue_support : ∀ {I K : Type} {d : Law (Cube I)} {e : Law (Cube K)} {F : Cube I → Prop} {G : Cube K → Prop},
  Supported d F →
    Supported e G → ∀ (he : Balanced e) (i : Option I) (j : Option K), Supported (glue d e he i j) (joinEvent F G i j)
@glue_tensor : ∀ {I K : Type} (d : Law (Cube I)) (e : Law (Cube K)) (he : Balanced e) (i : Option I) (j : Option K)
  (u : Cube I → ℚ) (v : Cube K → ℚ),
  ((glue d e he i j).e fun x => u (x ∘ Sum.inl) * v (x ∘ Sum.inr)) =
    e.e v * d.e u + (e.e fun y => socket j y * v y) * d.e fun x => socket i x * u x
@Law.sum : ∀ {X J : Type} (d : Law X) (S : Finset J) (f : J → X → ℚ), (d.e fun x => ∑ j ∈ S, f j x) = ∑ j ∈ S, d.e (f j)
@rad_pair : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (a b : Vec V),
  ((uniformLaw (Cube V)).e fun s => rad Finset.univ a s * rad Finset.univ b s) = ∑ i, a i * b i
@rad_fourth : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (a : Vec V),
  ((uniformLaw (Cube V)).e fun s => rad Finset.univ a s ^ 4) ≤ 3 * (∑ i, a i ^ 2) ^ 2
clip_bound : ∀ (x : ℚ), |clip x| ≤ 128
clip_error : ∀ (x y : ℚ), 16384 * |x * y - clip x * clip y| ≤ x ^ 4 + y ^ 4
@centered_mean : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (p : Poly V),
  Centered p → (uniformLaw (Cube V)).e (evalQ p) = 0
@pile_mono : ∀ {V E : Type} [inst : DecidableEq V] [inst_1 : Fintype E] (a : E → V) (v : V) {f g : E → ℚ},
  (∀ (e : E), a e = v → f e ≤ g e) → pile a v f ≤ pile a v g
@pile_nn : ∀ {V E : Type} [inst : DecidableEq V] [inst_1 : Fintype E] (a : E → V) (v : V) {f : E → ℚ},
  (∀ (e : E), 0 ≤ f e) → 0 ≤ pile a v f
@pile_all : ∀ {V E : Type} [inst : DecidableEq V] [inst_1 : Fintype E] [inst_2 : Fintype V] (a : E → V) (w : E → ℚ),
  ∑ v, pile a v w = ∑ e, w e
@network_sparse : ∀ {V J E : Type} [inst : DecidableEq V] [inst_1 : Fintype E] (a b : E → V) (w : E → ℚ) (t : Tags J E)
  (d : Vec V) [inst_2 : DecidableEq J] {p : ℕ} {r τ : ℚ},
  0 < r →
    r ≤ 1 →
      0 < τ →
        2 * ↑(2 * p) ≤ τ * r ^ 3 →
          (∀ (v : V), 0 < d v) →
            (∀ (v : V), ((pile a v fun i => |w i|) + pile b v fun i => |w i|) ≤ d v) →
              (∀ (v : V) (j : J), ∀ c ∈ [a, b], (τ * pile c v fun i => if j ∈ t.lab i then |w i| else 0) ≤ d v) →
                Sparse (network a b w t d) p r
@network_bilinear : ∀ {V J E : Type} [inst : DecidableEq V] [inst_1 : Fintype E] (a b : E → V) (w : E → ℚ)
  (t : Tags J E) (d : Vec V) [inst_2 : Fintype V],
  (∀ (v : V), 0 < d v) →
    ∀ (s : Cube J) (x y : Vec V),
      innerQ d x (transfer (network a b w t d) s y) =
        ∑ i, w i * phase s (t.lab i) * (x (a i) * y (b i) + x (b i) * y (a i))
@network_bound : ∀ {V J E : Type} [inst : DecidableEq V] [inst_1 : Fintype E] (a b : E → V) (w : E → ℚ) (t : Tags J E)
  (d : Vec V) [inst_2 : Fintype V] [inst_3 : DecidableEq J] {k : ℕ} {r δ : ℚ},
  Sparse (network a b w t d) (2 ^ (k + 1)) r →
    (∀ (v : V), 0 < d v) →
      0 < δ →
        ∃ P,
          Splits P ∧
            P (initial J) ≤ ↑(Fintype.card V) * (2 * r) ^ 2 ^ (k + 1) ∧
              ∀ (s : Cube J),
                0 ≤ P (phase s) ∧
                  (P (phase s) < δ ^ 2 ^ (k + 1) →
                    ∀ (x : Vec V),
                      (∀ (v : V), x v ^ 2 = 1) →
                        2 * |∑ i, w i * phase s (t.lab i) * (x (a i) * x (b i))| ≤ δ * ∑ v, d v)
@Scale.tpos : ∀ {m n : ℚ} (g : Scale m n), 0 < g.τ
@deg_nn : ∀ {J V : Type} [inst : Fintype J] [inst_1 : DecidableEq V] (a : J → V) (v : V), 0 ≤ deg a v
@deg_all : ∀ {J V : Type} [inst : Fintype J] [inst_1 : Fintype V] [inst_2 : DecidableEq V] (a : J → V),
  ∑ v, deg a v = ↑(Fintype.card J)
@heavy_control : ∀ {J I : Type} [inst : DecidableEq J] [inst_1 : Fintype J] [inst_2 : Fintype I]
  [inst_3 : DecidableEq I] (g : Scale ↑(Fintype.card I) ↑(Fintype.card J)) (a b c : J → I) (w : J → ℚ),
  (∀ (i : J), |w i| ≤ 1) →
    (∀ (i : J), w i ≠ 0 → g.τ ≤ deg (joint a b) (joint a b i)) →
      Controls g g.budget (2 * tol * ↑(Fintype.card J)) (cubicSum a b c w)
@goldreich_gap : ∀ {M : Type} [inst : Fintype M] [Nonempty M],
  ∀ u ∈ rows, notParity u.rep = true → ∀ r < 16, MeanGap leftWire rightWire (gate (negateInputs u.rep r))
@homogeneous_bound : ∀ {M J : Type} [inst : Fintype M] [inst_1 : DecidableEq M] [Nonempty M] [inst_3 : Fintype J]
  [inst_4 : DecidableEq J],
  ∀ u ∈ rows,
    notParity u.rep = true →
      ∀ r < 16,
        ↑(Finset.filter (Miss leftWire rightWire (gate (negateInputs u.rep r))) Finset.univ).card *
            (1 + (1 / 10000) ^ 2) ^ Fintype.card J ≤
          ↑(Fintype.card (Cube M)) * ↑(Fintype.card (Fin 4 → M)) ^ Fintype.card J
@image_bound : ∀ {M J : Type} [inst : Fintype M] [inst_1 : DecidableEq M] [inst_2 : Fintype J] (G : Cube M → Cube J),
  (Finset.image G Finset.univ).card ≤ 2 ^ Fintype.card M
@false_positive : ∀ {M J : Type} [inst : Fintype M] [DecidableEq M] [inst_2 : Fintype J] [inst_3 : DecidableEq J]
  (w : J → Fin 4 → M),
  0 < Fintype.card J →
    ↑(Finset.filter (High (fun c => leftWire c ∘ w) fun c => rightWire c ∘ w) Finset.univ).card *
        (1 + (1 / 1000000000) ^ 2) ^ Fintype.card J ≤
      11 * (2 ^ (Fintype.card M + 1) * 2 ^ (Fintype.card M + 1)) * 2 ^ Fintype.card J
@linear_tail : ∀ {n : ℕ} {p b u : ℚ},
  0 ≤ p → p * (1 + u ^ 2) ^ n ≤ b → ∀ (k d : ℕ), 1 ≤ ↑d * u ^ 2 → d * k ≤ n → p * 2 ^ k ≤ b
sub_square_sample : gates.length = 60 ∧
  outside.length = 60 ∧ gates.length < 8 ^ 2 ∧ ∀ (x : Cube (Fin 8)), liveMux x ≠ outside
live_avoid : Avoid liveMux
@scale_exists : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (R : ℕ),
  1 ≤ R → Fintype.card I + 1 ≤ R ^ 16 → stretch R ≤ Fintype.card J → ∃ g, 45 * g.budget < tol ^ g.power
@universal_kikuchi : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (pred : J → ℕ),
  (∀ (j : J), pred j < 65536) →
    ∀ (w : J → Fin 4 → I) (R : ℕ),
      1 ≤ R →
        Fintype.card I + 1 ≤ R ^ 16 →
          19495 * Fintype.card I + 19494 + stretch R ≤ Fintype.card J → Avoid fun x j => table (pred j) (x ∘ w j)
subquadratic_gap : ∀ (R : ℕ), stretch R * R ^ 5 = 256 * 400000000 ^ 3 * (R ^ 16) ^ 2
@light_control : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [inst_2 : DecidableEq J]
  [inst_3 : Fintype J] (g : Scale ↑(Fintype.card I) ↑(Fintype.card J)) (a b c : J → I) (w : J → ℚ),
  (∀ (i : J), |w i| ≤ 1) →
    (∀ (i : J), w i ≠ 0 → deg (joint a b) (a i, b i) ≤ g.τ) →
      (∀ (i : J), w i ≠ 0 → deg (joint a c) (a i, c i) ≤ g.τ) →
        Controls g g.budget (↑(Fintype.card J) / 1000) (cubicSum a b c w)
@cubic_control : ∀ {I J : Type} [DecidableEq I] [inst : Fintype I] [inst_1 : DecidableEq J] [inst_2 : Fintype J]
  (g : Scale ↑(Fintype.card I) ↑(Fintype.card J)) (a b c : J → I) (w : J → ℚ),
  (∀ (i : J), |w i| ≤ 1) → Controls g (3 * g.budget) (↑(Fintype.card J) / 500) (cubicSum a b c w)
@degree_mul : ∀ {I : Type} {f g : Cube I → ℚ} {a b : ℕ}, Degree a f → Degree b g → Degree (a + b) fun x => f x * g x
@cycle_upper : ∀ {I : Type} [inst : Fintype I],
  Degree (Fintype.card I) bentTest ∧ ∀ (x : Cube (I × Bool)), 1 ≤ bentSign x * bentTest x
@cycle_lower : ∀ {I : Type} [inst : Fintype I] [DecidableEq I] {d : ℕ} {q : Cube (I × Bool) → ℚ},
  Degree d q → (∀ (x : Cube (I × Bool)), 1 ≤ bentSign x * q x) → Fintype.card I ≤ d
cycle_threshold : ∀ (m N L : ℕ), 2 ≤ L → ((m ^ 3) ^ L ≤ (N ^ 2) ^ L ↔ m ^ 3 ≤ N ^ 2)
@pull_spec : ∀ {I : Type} (w : Fin 4 → I) (z : Four) (q : Poly (Fin 4)) (x : Cube I),
  cost (pullQ w z q) = cost q ∧ evalQ (pullQ w z q) x = evalQ q (wires w z x)
pin_data : ∀ r ∈ core,
  singlePin r = true → ∃ k q, cost q ≤ 14 ∧ ∀ (x : Four), 1 ≤ sign (table r.t x) * evalQ q x + ↑r.tier * sign (x k)
@paired_pins : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (f : Four → Bool) (k : Fin 4) (q : Poly (Fin 4))
  (c : ℚ) {L : ℕ},
  1 ≤ L →
    cost q ≤ ↑L →
      (∀ (x : Four), 1 ≤ sign (f x) * evalQ q x + c * sign (x k)) →
        ∀ (w v : J → Fin 4 → I) (z t : J → Four),
          (∀ (j : J), w j k = v j k ∧ z j k ≠ t j k) →
            108 * L ^ 2 * (Fintype.card I + 1) ≤ 2 * Fintype.card J →
              Avoid fun x => (fun j => f (wires (w j) (z j) x), fun j => f (wires (v j) (t j) x))
@bounded_ratio : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq I] (f : Four → Bool)
  (k : Fin 4) (q : Poly (Fin 4)) {L Λ : ℚ},
  1 ≤ L →
    0 < Λ →
      cost q ≤ L →
        (∀ (x : Four), 1 ≤ sign (f x) * evalQ q x + sign (x k)) →
          ∀ (w v : J → Fin 4 → I),
            (∀ (i : I), uses w i + uses v i ≤ Λ * (pins w k i + pins v k i)) →
              (864 * (2 * L) * Λ) ^ 2 * (↑(Fintype.card I) + 1) ≤ ↑(Fintype.card J) →
                Avoid fun x => (fun j => f (x ∘ w j), fun j => f (x ∘ v j))
@inner_sym : ∀ {V : Type} [inst : Fintype V] (d x y : Vec V), innerQ d x y = innerQ d y x
@inner_cs : ∀ {V : Type} [inst : Fintype V] {d : Vec V},
  (∀ (i : V), 0 < d i) → ∀ (x y : Vec V), innerQ d x y ^ 2 ≤ innerQ d x x * innerQ d y y
@trace_controls : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {d : Vec V},
  (∀ (i : V), 0 < d i) →
    ∀ {M : Vec V → Vec V},
      Reversible d M →
        ∀ (k : ℕ),
          have T := ∑ i, M^[2 ^ (k + 1)] (unitV i) i;
          0 ≤ T ∧ ∀ (δ : ℚ), 0 < δ → T < δ ^ 2 ^ (k + 1) → ∀ (x : Vec V), |innerQ d x (M x)| ≤ δ * innerQ d x x
@paths_apply : ∀ {V J E : Type} [inst : Fintype E] (A : Walk J V E) (s : Cube J),
  (∀ (e : E) (S : Finset J), phase s (A.change e S) = phase s S * phase s (A.label e)) →
    ∀ (x : Vec V) (n : ℕ) (S : Finset J) (u : V), paths A (phase s) x n S u = phase s S * (transfer A s)^[n] x u
@power_certificate : ∀ {V J E : Type} [inst : Fintype V] [inst_1 : DecidableEq V] [inst_2 : Fintype E] (A : Walk J V E)
  (s : Cube J),
  (∀ (e : E) (S : Finset J), phase s (A.change e S) = phase s S * phase s (A.label e)) →
    ∀ {d : Vec V},
      (∀ (i : V), 0 < d i) →
        Reversible d (transfer A s) →
          ∀ (k : ℕ),
            have T := walkTrace A (2 ^ (k + 1)) (phase s);
            0 ≤ T ∧
              ∀ (δ : ℚ), 0 < δ → T < δ ^ 2 ^ (k + 1) → ∀ (x : Vec V), |innerQ d x (transfer A s x)| ≤ δ * innerQ d x x
certificates : List.map Record.t records = List.map Row.rep (List.filter (fun r => !r.quad) rows) ∧
  records.all verified = true ∧ List.map Record.t core = List.map Row.rep survivors ∧ core.all primalOK = true
dichotomy : (countWhere fun r => r.tier == 0) = (18, 4064) ∧
  (countWhere fun r => r.tier != 0) = (11, 2528) ∧
    countWhere singlePin = (7, 1504) ∧
      (countWhere fun r => r.tier != 0 && decide (List.length r.a > 1)) = (4, 1024) ∧
        (countWhere fun r => r.tier == 1) = (6, 1376) ∧ (countWhere fun r => r.tier == 3) = (5, 1152)
offset_counts : (countWhere fun r => mass r.a == r.den) = (13, 3440) ∧
  (countWhere fun r => mass r.a == 3 * r.den) = (15, 3120) ∧
    (countWhere fun r => mass r.a == 5 * r.den) = (1, 32) ∧
      List.map Record.t (List.filter singlePin core) = [873, 1657, 1721, 1785, 5739, 5769, 6038] ∧
        (core.all fun r =>
            !singlePin r ||
              List.all r.a fun z =>
                z.2 == ↑r.tier * ↑r.den &&
                  points.all fun x => z.1.testBit x || r.t.testBit x == (r.t.testBit 0 ^^ (character 15).testBit x)) =
          true
expansion_counts : expanded singlePin = (200, 60448) ∧
  (expanded fun r => r.tier == 1) = (199, 60320) ∧ (expanded fun r => r.tier != 0) = (204, 61472)
@round_box : ∀ {I J : Type} [inst : Fintype J] [Fintype I] [DecidableEq I] (a b : J → I) (y : Cube J),
  SmallSigns a b y →
    ∀ (x z : Vec I), bilinearScore a b y (clip ∘ x) (clip ∘ z) ≤ 16384 * (↑(Fintype.card J) / 100000000)
@relaxation_bound : ∀ {I J V : Type} [inst : Fintype J] [Fintype I] [DecidableEq I] [inst_3 : Fintype V] [DecidableEq V]
  (a b : J → I) (y : Cube J),
  SmallSigns a b y → ∀ (p q : I → Vec V), UnitRows p → UnitRows q → gramScore a b y p q ≤ ↑(Fintype.card J) / 1000
@samples : ∀ {M : Type} [inst : Fintype M] (x : Cube M) (f : Four → ℚ),
  ∑ w, f (x ∘ w) = ∑ s, f s * ∏ i, countVal x (s i)
@law_of_four : ∀ {M : Type} [inst : Fintype M] [Nonempty M] (x : Cube M),
  ∃ t,
    0 ≤ t ∧ t ≤ 1 ∧ ∀ (p : ℕ), ∑ w, sign (table p (x ∘ w)) = ↑(Fintype.card (Fin 4 → M)) * ((controls p).atPoint t / 12)
@adaptive_kikuchi : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (pred : J → ℕ),
  (∀ (j : J), pred j < 65536) →
    ∀ (w : J → Fin 4 → I) (k n : ℕ),
      45 * (Fintype.card I + 1) ^ 2 < 2 ^ 2 ^ (k + 1) →
        threshold k * (Fintype.card I + 1) ≤ n →
          2 * threshold k ^ 2 * (Fintype.card I + 1) ^ 3 ≤ n ^ 2 →
            19495 * Fintype.card I + 19494 + n ≤ Fintype.card J → Avoid fun x j => table (pred j) (x ∘ w j)
@full_sign : ∀ {I J : Type} [inst : Fintype I] [DecidableEq I] [Nonempty I] (q : J → Terms I) {L : ℚ},
  1 ≤ L →
    (∀ (j : J), cost (q j) ≤ L) →
      ∀ (S : Finset J) (a : ℚ),
        0 < a →
          ↑S.card * ↑(Fintype.card I) ≤ a ^ 2 →
            ∃ s, ∀ (x : Vec I), (∀ (i : I), x i ^ 2 = 1) → ∑ j ∈ S, sign (s j) * value (q j) x ≤ 432 * L * a
@phase_toggle : ∀ {J : Type} [inst : DecidableEq J] (s : Cube J) (S : Finset J) (i : J),
  phase s (toggle S i) = sign (s i) * phase s S
@toggle_size : ∀ {J : Type} [inst : DecidableEq J] (S : Finset J) (i : J),
  (toggle S i).card = if i ∈ S then S.card - 1 else S.card + 1
@split_sum : ∀ {J I : Type} (s : Finset I) (P : I → Potential J),
  (∀ i ∈ s, Splits (P i)) → Splits fun a => ∑ i ∈ s, P i a
@greedy_bound : ∀ {J : Type} [inst : DecidableEq J] [inst_1 : Fintype J] (P : Potential J),
  Splits P → P (phase (greedy P ∅ Finset.univ.toList fun x => false)) ≤ P (initial J)
@kikuchi_square : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [inst_2 : DecidableEq J]
  [inst_3 : Fintype J] (a b c : J → I) (w : J → ℚ) (k : I → ℚ),
  (∀ (v : I), deg a v ≤ k v) →
    (∀ (v : I), 0 < k v) →
      (∀ (i : J), |w i| ≤ 1) →
        ∀ (s : Cube J) (x : Cube I),
          cubicSum a b c w s x ^ 2 ≤ (∑ v, k v) * (↑(Fintype.card I) + edgeValue a b c w k s x)
@product_tail : ∀ {J : Type} [inst : Fintype J] (u : ℚ),
  0 < u →
    u ≤ 1 / 4 →
      ∀ (z : J → ℚ),
        (∀ (i : J), |z i| ≤ 2) →
          10 * u * ↑(Fintype.card J) ≤ ∑ j, z j → (1 + u ^ 2) ^ Fintype.card J ≤ ∏ j, (1 + u * z j)
@simultaneous_tail : ∀ {J A X : Type} [inst : Fintype J] [inst_1 : DecidableEq J] [inst_2 : Fintype A]
  [inst_3 : Fintype X] (bad : (J → A) → Prop) [inst_4 : DecidablePred bad] (Z : X → J → A → ℚ) (u : ℚ),
  0 < u →
    u ≤ 1 / 4 →
      (∀ (x : X) (j : J) (a : A), |Z x j a| ≤ 2) →
        (∀ (x : X) (j : J), ∑ a, Z x j a ≤ 0) →
          (∀ (s : J → A), bad s → ∃ x, 10 * u * ↑(Fintype.card J) ≤ ∑ j, Z x j (s j)) →
            ↑(Finset.filter bad Finset.univ).card * (1 + u ^ 2) ^ Fintype.card J ≤
              ↑(Fintype.card X) * ↑(Fintype.card A) ^ Fintype.card J
@high_of_score : ∀ {I J C : Type} [inst : Fintype J] [inst_1 : Fintype I] (a b : C → J → I) (y : Cube J) (c : C)
  (s t : Cube I), ↑(Fintype.card J) / 600 ≤ bilinearScore (a c) (b c) y (sign ∘ s) (sign ∘ t) → High a b y
@uniform_output : ∀ {I J C : Type} [inst : Fintype J] [inst_1 : DecidableEq J] [inst_2 : Fintype I]
  [inst_3 : DecidableEq I] [inst_4 : Fintype C] (a b : C → J → I),
  0 < Fintype.card J →
    ↑(Finset.filter (High a b) Finset.univ).card * (1 + (1 / 1000000000) ^ 2) ^ Fintype.card J ≤
      ↑(Fintype.card (C × Cube I × Cube I)) * 2 ^ Fintype.card J
@random_wiring : ∀ {I J C A M : Type} [inst : Fintype J] [inst_1 : DecidableEq J] [inst_2 : Fintype I]
  [inst_3 : Fintype A] [inst_4 : Fintype M] [inst_5 : DecidableEq M] (a b : C → A → I) (G : Cube M → A → Bool),
  MeanGap a b G →
    ↑(Finset.filter (Miss a b G) Finset.univ).card * (1 + (1 / 10000) ^ 2) ^ Fintype.card J ≤
      ↑(Fintype.card (Cube M)) * ↑(Fintype.card A) ^ Fintype.card J
@npn_dual : ∀ {f g : Four → Bool}, NPN f g → ∀ {t : ℚ}, (∃ d, Dual f d t) → ∃ d, Dual g d t
@npn_primal : ∀ {f g : Four → Bool}, NPN f g → ∀ {B : ℚ}, Primal f B → Primal g B
@npn_optimum : ∀ {f g : Four → Bool}, NPN f g → ∀ {b t : ℚ}, Optimum f b t → Optimum g b t
universal_beta : ∀ n < 65536,
  ¬DegreeTwo (table n) → ((∃ d, Dual (table n) d 0) ∧ ∀ (b : ℚ), ¬Primal (table n) b) ∨ ∃ b t, Optimum (table n) b t
@universal_centered : ∀ {g : Four → Bool},
  ∀ r ∈ rows, r.hard = true → NPN (table r.rep) g → ∃ q a, Centered a ∧ Offset g q a ∧ cost q ≤ 14
input_translation : ∀ (t : ℕ) (z x : Four), table (negateInputs t (encode z)) x = table t fun i => x i ^^ z i
@translated_gap : ∀ {M : Type} [inst : Fintype M] [Nonempty M],
  ∀ u ∈ rows,
    notParity u.rep = true →
      ∀ (f : Four → Bool),
        NPN (table u.rep) f →
          ∃ π, MeanGap (fun c => leftWire c ∘ ⇑(reorder π)) (fun c => rightWire c ∘ ⇑(reorder π)) fun x w => f (x ∘ w)
parity_form : ∀ (x : Four), table 15555 x = !(x 1 ^^ x 2 ^^ x 3) ∧ table 27030 x = (x 0 ^^ x 1 ^^ x 2 ^^ x 3)
@every_function : ∀ {M : Type} [inst : Fintype M] [Nonempty M],
  ∀ n < 65536,
    ParityClass (table n) ∨
      ∃ π, MeanGap (fun c => leftWire c ∘ ⇑(reorder π)) (fun c => rightWire c ∘ ⇑(reorder π)) (gate n)
@trace_splits : ∀ {J V E : Type} [inst : Fintype E] (A : Walk J V E) [inst_1 : Fintype V] [inst_2 : DecidableEq V]
  (p : ℕ), Splits (walkTrace A p)
@path_estimate : ∀ {J V E : Type} [inst : Fintype E] (A : Walk J V E) [inst_1 : DecidableEq J] {p : ℕ} {r : ℚ},
  Sparse A p r →
    ∀ (x : Vec V),
      (∀ (u : V), |x u| ≤ 1) →
        ∀ (n : ℕ) (S : Finset J) (u : V),
          S.card + 2 * n ≤ 2 * p → |paths A (initial J) x n S u| ≤ (2 * r) ^ n * r ^ S.card
@trace_budget : ∀ {J V E : Type} [inst : Fintype E] (A : Walk J V E) [inst_1 : DecidableEq J] [inst_2 : Fintype V]
  [inst_3 : DecidableEq V] {p : ℕ} {r : ℚ}, Sparse A p r → walkTrace A p (initial J) ≤ ↑(Fintype.card V) * (2 * r) ^ p
```
