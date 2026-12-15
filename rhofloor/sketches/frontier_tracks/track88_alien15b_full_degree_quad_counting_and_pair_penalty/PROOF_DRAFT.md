# Track 88 · Proof guide

The [brief](BRIEF.md) gives a short map. The sections below follow the module
order of the [capstone](../../../RhoFloor/Frontier/Track88.lean). Each proof
explanation is followed by the exact signatures it concerns. These signatures
fix all variables and hypotheses, including nonemptiness, finiteness, rank,
size and sign restrictions.

Track 74 supplies F = ZMod 2, Cube n = Fin n → F, and Deg d defined recursively
by constancy at zero and degree reduction for every additive derivative. It
also supplies the affine composition, sign, normal form, inversion, Parseval,
powering and fixed-depth sampler lemmas. All errors here refer to real or
complex means. Counting costs in the original blueprint involve additional
machine and description assumptions.

## [Ball](../../../RhoFloor/Frontier/Track88Ball.lean)

**1D and 2D.** Evaluate a low-degree function on supports of size at most d.
The kernel vanishes by the coordinate-derivative argument in Rank. In the
opposite direction synthesize squarefree monomials. At a minimum-size nonzero
coefficient every other surviving monomial would be indexed by a proper
subset, contradicting minimality. Injections both ways give the dimension.
Partition the supports by cardinality and use zero binomial coefficients beyond
n. At d = 1 and 2 this also counts the freedom in a transcript description.

```lean
RhoFloor.Track88.evaluation_injective : ∀ (n d : ℕ), Function.Injective ⇑(RhoFloor.Track88.evaluateBall n d)
RhoFloor.Track88.synthesis_injective : ∀ (n d : ℕ), Function.Injective ⇑(RhoFloor.Track88.synthesize n d)
RhoFloor.Track88.ball_dimension : ∀ (n d : ℕ),
  Module.finrank RhoFloor.Track74.F ↥(RhoFloor.Track88.low n d) = ∑ j ∈ Finset.range (d + 1), n.choose j
RhoFloor.Track88.quadratic_dimension : ∀ (n : ℕ),
  Module.finrank RhoFloor.Track74.F ↥(RhoFloor.Track88.low n 2) = 1 + n + n.choose 2 ∧
    Module.finrank RhoFloor.Track74.F ↥(RhoFloor.Track88.low n 1) = n + 1
```

## [Block](../../../RhoFloor/Frontier/Track88Block.lean)

**1E.** The complex cube root is given by its two real coordinates. Squaring
the imaginary part proves the three norm identities. Pair a subset omitting
the chosen index with its extension. The signed majority difference is two
exactly on the 37-subsets of the remaining 74 indices. The phase difference
is the old phase times 1−ω. The subset product expansion sums these phases.
Both coefficients are unnormalized, so the factor 2^75 cancels in the ratio.
Subtract this multiple of signed majority and use the triangle inequality.

```lean
RhoFloor.Track88.phase_norms : ‖RhoFloor.Track88.root3‖ = 1 ∧
  ‖1 + RhoFloor.Track88.root3‖ = 1 ∧
    ‖1 - RhoFloor.Track88.root3‖ = √3 ∧ RhoFloor.Track88.root3 ^ 2 + RhoFloor.Track88.root3 + 1 = 0
RhoFloor.Track88.pair_singleton : ∀ (f : RhoFloor.Track88.Block → ℂ) (i : Fin 75),
  RhoFloor.Track88.singletonSum f i = ∑ s ∈ (Finset.univ.erase i).powerset, (f s - f (insert i s))
RhoFloor.Track88.majority_singleton : ∀ (i : Fin 75),
  RhoFloor.Track88.singletonSum RhoFloor.Track88.majoritySign i = 2 * ↑(Nat.choose 74 37)
RhoFloor.Track88.phase_singleton : ∀ (i : Fin 75),
  RhoFloor.Track88.singletonSum RhoFloor.Track88.phase i =
    (1 + RhoFloor.Track88.root3) ^ 74 * (1 - RhoFloor.Track88.root3)
RhoFloor.Track88.cancel_singleton : ∀ (i : Fin 75),
  RhoFloor.Track88.singletonSum (fun s => RhoFloor.Track88.phase s - RhoFloor.Track88.adjust s) i = 0
RhoFloor.Track88.adjust_bound : ∀ (s : RhoFloor.Track88.Block),
  ‖RhoFloor.Track88.adjust s‖ = RhoFloor.Track88.correction ∧
    ‖RhoFloor.Track88.phase s - RhoFloor.Track88.adjust s‖ ≤ 1 + RhoFloor.Track88.correction
```

## [Combination](../../../RhoFloor/Frontier/Track88Combination.lean)

**1A and 1C.** A mask of the dense outputs has degree at most two by linearity
and summation. Choose its Track 74 normal form and use the real-valued top
indicator in Walsh inversion. A point mass has one contributing input at
each frequency. For parity, the alternating constant sum is zero on every
nonempty set and the other sum has equal signs throughout. Splitting subsets
on the last index yields equality in the coefficient bound. In a join, the
contributing subsets are exactly the subsets of the accepting indices. Average
the two pointwise error inequalities after allowing the top to vary with x.

```lean
@RhoFloor.Track88.dense_count : ∀ {n m : ℕ} (G : RhoFloor.Track74.Cube m → RhoFloor.Track74.F)
  (Q : RhoFloor.Track74.Cube n → RhoFloor.Track74.Cube m),
  RhoFloor.Track88.QuadraticList Q →
    ∃ k c,
      (∀ (a : RhoFloor.Track74.Cube m),
          RhoFloor.Track74.Normal (fun x => RhoFloor.Track74.dot a (Q x)) Finset.univ (k a) (c a)) ∧
        ↑(RhoFloor.Track74.sat Finset.univ (G ∘ Q)) =
          ∑ a, RhoFloor.Track74.hat (fun y => if G y = 1 then 1 else 0) a * (2 ^ n * c a / 2 ^ k a)
@RhoFloor.Track88.point_dense : ∀ {m : ℕ} (x a : RhoFloor.Track74.Cube m),
  RhoFloor.Track74.hat (fun y => if y = x then 1 else 0) a ≠ 0
@RhoFloor.Track88.parity_extreme : ∀ {ι : Type} [inst : DecidableEq ι] (s : Finset ι),
  have g := fun t => (1 - (-1) ^ t.card) / 2;
  (∑ t ∈ s.powerset, if t = ∅ then 0 else |RhoFloor.Track88.coeff g t|) = (3 ^ s.card - 1) / 2
@RhoFloor.Track88.join_events : ∀ {n : ℕ} {ι : Type} [inst : DecidableEq ι] (S : Finset ι) (g : Finset ι → ℝ)
  (Y : RhoFloor.Track74.Cube n → Finset ι),
  (∀ (x : RhoFloor.Track74.Cube n), Y x ⊆ S) →
    (Finset.univ.expect fun x => g (Y x)) =
      ∑ t ∈ S.powerset, RhoFloor.Track88.coeff g t * Finset.univ.expect fun x => if t ⊆ Y x then 1 else 0
@RhoFloor.Track88.hybrid_average : ∀ {n : ℕ} {ι : Type} [DecidableEq ι] (S : Finset ι)
  (g A B : RhoFloor.Track74.Cube n → Finset ι → ℝ),
  (∀ (x : RhoFloor.Track74.Cube n) (t : Finset ι), |g x t - 1 / 2| ≤ 1 / 2) →
    ∀ {η : ℝ},
      0 ≤ η →
        (∀ (x : RhoFloor.Track74.Cube n), A x ∅ = B x ∅) →
          (∀ (x : RhoFloor.Track74.Cube n), ∀ t ∈ S.powerset, |A x t - B x t| ≤ η) →
            |(Finset.univ.expect fun x => ∑ t ∈ S.powerset, RhoFloor.Track88.coeff (g x) t * A x t) -
                  Finset.univ.expect fun x => ∑ t ∈ S.powerset, RhoFloor.Track88.coeff (g x) t * B x t| ≤
              (3 ^ S.card - 1) / 2 * η
```

## [Consequences](../../../RhoFloor/Frontier/Track88Consequences.lean)

**1A, 1D, 2C and 2D.** Extend arbitrary values on the disagreement set by zero.
Its image contains each error times a low-degree function and its dimension is
at most the size of that set. Iterate the layer recurrence from the quadratic
base. For a nonzero residual count the tests that miss it and sum over all
assignments. With n+1 tests the sum is strictly smaller than the number of test
tuples. For the grid, the point at row p and column q belongs to both crosses.
The given occurrence intervals therefore meet pairwise. Apply interval Helly
and then the hitting bound. The last inequalities specialize the integer width
comparison to one, two and three copies.

```lean
@RhoFloor.Track88.rank_error : ∀ {n d : ℕ} (f p : RhoFloor.Track74.Cube n → RhoFloor.Track74.F),
  RhoFloor.Track74.Deg d p →
    ∀ (a : ℕ),
      Module.finrank RhoFloor.Track74.F ↥(RhoFloor.Track88.augmented (RhoFloor.Track88.low n a) f) ≤
        ∑ j ∈ Finset.range (a + d + 1), n.choose j + {x | f x ≠ p x}.card
RhoFloor.Track88.rs_layers : ∀ (t d : ℕ) (gate : ℕ → ℕ),
  gate 0 ≤ 2 → (∀ (i : ℕ), gate (i + 1) ≤ gate i * t) → gate d ≤ 2 * t ^ d
@RhoFloor.Track88.linear_test_union : ∀ {n a : ℕ} (bad : RhoFloor.Track74.Cube n → RhoFloor.Track74.Cube a),
  ∃ A, ∀ (x : RhoFloor.Track74.Cube n), bad x ≠ 0 → RhoFloor.Track88.orTest A (bad x) ≠ 0
@RhoFloor.Track88.grid_bag : ∀ {n : ℕ},
  0 < n →
    ∀ (bag : ℕ → Finset (Fin n × Fin n)) (lo hi : Fin n × Fin n → ℕ),
      (∀ (p : Fin n × Fin n) (k : ℕ), lo p ≤ k ∧ k ≤ hi p ↔ ∃ x ∈ bag k, x.1 = p.1 ∨ x.2 = p.2) →
        (∀ (x : Fin n × Fin n), ∃ k, x ∈ bag k) → ∃ k, n ≤ (bag k).card
RhoFloor.Track88.copy_limits : ∀ (n m : ℕ),
  0 < n →
    (m < n ↔ m ≤ n - 1) ∧
      (2 * m < n ↔ m ≤ (n - 1) / 2) ∧ (3 * m < n ↔ m ≤ (n - 1) / 3) ∧ (2 * m ≥ n → ¬(2 * m < n ∨ 3 * m < n))
```

## [Cuts](../../../RhoFloor/Frontier/Track88Cuts.lean)

**2A.** Mixed vanishing is expressed by translation invariance of the first
difference. Periods form a subspace since translations compose and each scalar
is zero or one. Exchange the two directions, extend by span twice, then take the
constant increment at the coset base. Conversely compare a basis increment at
zero and at the second basis vector. For two affine factors, if the first
linear part is nonzero, choose a vector where it takes value one. Vanishing
of the polar form forces the other part to be zero or equal to the first.
The dependent cases reduce to multiplication by constants, idempotence or
complementarity. A linear complement indexes the coset sum bijectively.

```lean
@RhoFloor.Track88.mixed_symm : ∀ {n m : ℕ} {H : RhoFloor.Track74.Cube n → RhoFloor.Track74.Cube m}
  {u v : RhoFloor.Track74.Cube n}, RhoFloor.Track88.mixed H u v → RhoFloor.Track88.mixed H v u
@RhoFloor.Track88.basis_cut : ∀ {n m : ℕ} (H : RhoFloor.Track74.Cube n → RhoFloor.Track74.Cube m)
  (U : Submodule RhoFloor.Track74.F (RhoFloor.Track74.Cube n)) {I : Type} (b : Module.Basis I RhoFloor.Track74.F ↥U),
  (∀ (x : RhoFloor.Track74.Cube n), RhoFloor.Track74.Aff fun u => H (x + ↑u)) ↔
    ∀ (i j : I), RhoFloor.Track88.mixed H ↑(b i) ↑(b j)
@RhoFloor.Track88.product_affine : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track74.F V]
  (a b : V →ₗ[RhoFloor.Track74.F] RhoFloor.Track74.F) (c e : RhoFloor.Track74.F),
  (RhoFloor.Track74.Deg 1 fun x => (a x + c) * (b x + e)) ↔ a = 0 ∨ b = 0 ∨ a = b
@RhoFloor.Track88.coset_count : ∀ {n k : ℕ} (U : Submodule RhoFloor.Track74.F (RhoFloor.Track74.Cube n)),
  Module.finrank RhoFloor.Track74.F ↥U + k = n →
    ∀ (f : RhoFloor.Track74.Cube n → ℕ),
      ∃ reps, Fintype.card (RhoFloor.Track74.Cube k) = 2 ^ k ∧ ∑ x, f x = ∑ a, ∑ u, f (reps a + ↑u)
```

## [Degree](../../../RhoFloor/Frontier/Track88Degree.lean)

**1A.** Split the cube at coordinate zero. A degree below n forces zero table
parity by taking the first-coordinate derivative and restricting it to the
zero slice. Shannon expansion at the top adds at most the input degree per
coordinate. Apply this once to the identity coordinates and once to the
quadratic list. For sharpness, recursively group two inputs into their
product. Fibers have sizes three and one, so substitution preserves every
binary table sum. The last singleton and empty cases use the identity.
Pad both dimensions by zeros and restrict back to the active variables to
detect the point indicator's odd weight. Monotonicity of powers and integer
division give the strict enumeration boundary for positive q and n.

```lean
@RhoFloor.Track88.cube_sum : ∀ {n : ℕ} {R : Type} [inst : AddCommMonoid R] (f : RhoFloor.Track74.Cube (n + 1) → R),
  ∑ x, f x = ∑ x, f (RhoFloor.Track88.push 0 x) + ∑ x, f (RhoFloor.Track88.push 1 x)
@RhoFloor.Track88.parity_zero : ∀ {n d : ℕ} {f : RhoFloor.Track74.Cube n → RhoFloor.Track74.F},
  RhoFloor.Track74.Deg d f → d < n → ∑ x, f x = 0
@RhoFloor.Track88.top_degree : ∀ {m d : ℕ} {V : Type} [inst : AddCommGroup V]
  (G : RhoFloor.Track74.Cube m → RhoFloor.Track74.F) (Q : V → RhoFloor.Track74.Cube m),
  (∀ (i : Fin m), RhoFloor.Track74.Deg d fun x => Q x i) → RhoFloor.Track74.Deg (d * m) fun x => G (Q x)
@RhoFloor.Track88.degree_cap : ∀ {n : ℕ} (f : RhoFloor.Track74.Cube n → RhoFloor.Track74.F), RhoFloor.Track74.Deg n f
@RhoFloor.Track88.width_upper : ∀ {n m : ℕ} (G : RhoFloor.Track74.Cube m → RhoFloor.Track74.F)
  (Q : RhoFloor.Track74.Cube n → RhoFloor.Track74.Cube m),
  RhoFloor.Track88.QuadraticList Q → RhoFloor.Track74.Deg (min n (2 * m)) (G ∘ Q)
RhoFloor.Track88.pair_route : ∀ (n m : ℕ),
  m = (n + 1) / 2 →
    ∃ Q,
      RhoFloor.Track88.QuadraticList Q ∧ ∀ (f : RhoFloor.Track74.Cube m → RhoFloor.Track74.F), ∑ x, f (Q x) = ∑ y, f y
RhoFloor.Track88.width_tight : ∀ (n m : ℕ),
  ∃ G Q, RhoFloor.Track88.QuadraticList Q ∧ ∀ (d : ℕ), RhoFloor.Track74.Deg d (G ∘ Q) → min n (2 * m) ≤ d
RhoFloor.Track88.enumeration_boundary : ∀ (q m n : ℕ),
  0 < q → 0 < n → (2 ^ (q * m) < 2 ^ n ↔ m ≤ (n - 1) / q) ∧ (2 ≤ q → n ≤ 2 * m → n ≤ q * m)
```

## [Encoding](../../../RhoFloor/Frontier/Track88Encoding.lean)

**2D and 3A.** Count each chain before simplification, add m−1 products for
the final tree and deduct its terminal. For a parity output deduct all m
terminal products. Disjoint blocks of positive length can independently take
the zero or one vector, so all violation patterns occur. An exact linear sketch
must have zero kernel. Two copies per missing point contribute integer weight
two and binary weight zero. Each nonzero-block indicator has odd weight and
the product sum factors across blocks. Pull back by the supplied bijection
and apply the reverse-elimination bound separately to the two chain witnesses.
For OR on three bits every residual must vanish away from zero. Its total
parity is zero, so it also vanishes at zero. The coordinate equations define
the complementary point.

```lean
RhoFloor.Track88.chain_costs : ∀ (k m p : ℕ),
  2 ≤ k →
    1 ≤ m →
      have separate := (k - 1) * m;
      have shared := p + m;
      (separate + (m - 1), separate + (m - 1) - 1) = (k * m - 1, k * m - 2) ∧
        (separate, separate - m) = ((k - 1) * m, (k - 2) * m) ∧
          (shared + (m - 1), shared + (m - 1) - 1) = (p + 2 * m - 1, p + 2 * m - 2) ∧ (shared, shared - m) = (p + m, p)
@RhoFloor.Track88.disjoint_patterns : ∀ {k m : ℕ}, 0 < k → Function.Surjective RhoFloor.Track88.violation
@RhoFloor.Track88.sketch_floor : ∀ {k m n : ℕ},
  0 < k →
    ∀ (L : RhoFloor.Track74.Cube m →ₗ[RhoFloor.Track74.F] RhoFloor.Track74.Cube n),
      (∀ (x : Fin m → RhoFloor.Track74.Cube k),
          L (RhoFloor.Track88.violation x) = 0 → RhoFloor.Track88.violation x = 0) →
        Module.finrank RhoFloor.Track74.F ↥L.range = m ∧ m ≤ n
RhoFloor.Track88.doubled_clauses : ∀ (x : RhoFloor.Track74.Cube 3),
  (∑ p, if x = p.1 then 1 else 0) = 2 ∧ (∑ p, if x = p.1 then 1 else 0) = 0
@RhoFloor.Track88.disjoint_odd : ∀ {k m : ℕ}, 0 < k → ∑ x, RhoFloor.Track88.conjunction x = 1
@RhoFloor.Track88.disjoint_optimal : ∀ {k m : ℕ},
  0 < k →
    ∀ (s h : ℕ) (e : RhoFloor.Track74.Cube (k * m) ≃ (Fin m → RhoFloor.Track74.Cube k)),
      RhoFloor.Track88.Chain (RhoFloor.Track74.Cube (k * m)) s 1 (RhoFloor.Track88.conjunction ∘ ⇑e) →
        RhoFloor.Track88.Chain (RhoFloor.Track74.Cube (k * m)) h 2 (RhoFloor.Track88.conjunction ∘ ⇑e) →
          k * m - 1 ≤ s ∧ k * m - 2 ≤ h
@RhoFloor.Track88.or_three_not_mq : ∀ {I : Type} (q : I → RhoFloor.Track74.Cube 3 → RhoFloor.Track74.F),
  (∀ (i : I), RhoFloor.Track74.Deg 2 (q i)) → ¬∀ (x : RhoFloor.Track74.Cube 3), (∀ (i : I), q i x = 0) ↔ x ≠ 0
RhoFloor.Track88.point_mq : ∀ (x : RhoFloor.Track74.Cube 3), (∀ (i : Fin 3), x i = 0) ↔ x = 0
```

## [Endpoint](../../../RhoFloor/Frontier/Track88Endpoint.lean)

**1E.** Compare e with 2 and use monotonicity to convert the norm estimate to
a dyadic tolerance. When the cutoff fails, the extra full-expansion factor
is bounded by 2^j. At the integer floor of 15pB/16 both one-sided threshold
conditions apply. Multiplication by the exact leftover phase preserves the
norm. Using log 2 ≤ 1 converts the candidate count to a base-two bound.
The integer identities account for complemented bits, the remainder and
two rounded half-width lists.

```lean
@RhoFloor.Track88.dyadic_cutoff : ∀ {B : ℕ} (j : ℕ),
  24 * ↑j ≤ RhoFloor.Track88.deleted * ↑B → Real.exp (-RhoFloor.Track88.deleted * ↑B / 24) ≤ 1 / 2 ^ j
@RhoFloor.Track88.fallback : ∀ {B : ℕ} (j : ℕ), RhoFloor.Track88.deleted * ↑B < 24 * ↑j → 2 ^ (75 * ↑B / 2 ^ 84) ≤ 2 ^ j
RhoFloor.Track88.block_guarantee : ∀ (B r : ℕ),
  ∃ t,
    (∀ (x : Fin B → RhoFloor.Track88.Block) (left : ℂ),
        ‖left‖ = 1 →
          ‖left * ∏ i, RhoFloor.Track88.phase (x i) -
                left *
                  RhoFloor.Track88.trimmed t (RhoFloor.Track88.adjust ∘ x)
                    ((fun y => RhoFloor.Track88.phase y - RhoFloor.Track88.adjust y) ∘ x)‖ ≤
            Real.exp (-RhoFloor.Track88.deleted * ↑B / 24)) ∧
      2 ^ r * ↑{x | {i | x i ∈ RhoFloor.Track88.singletons}.card ≤ t}.card ≤ 2 ^ (75 * ↑B + ↑r - 75 * ↑B / 2 ^ 84)
RhoFloor.Track88.pair_phase : ∀ q ≤ 1, -↑q = ↑(1 - q) - 1
RhoFloor.Track88.merge_blocks : ∀ (M : ℕ), M = 75 * (M / 75) + M % 75 ∧ M % 75 ≤ 74 ∧ 2 * ((M + 1) / 2) ≤ M + 1
```

## [Flats](../../../RhoFloor/Frontier/Track88Flats.lean)

**2B.** For d = j+1 prove the stronger invariant
4·volume(d) ≥ 1+2/2^d. Multiplication by the next factor preserves it since
2^d ≥ 2. Split the first vector in the frame product and factor two from
the remaining terms to normalize the count. A full independent d-tuple
inside a direction spans it. The ambient tuple therefore recovers the
direction and then the basis. Count these pairs by a dependent sum, using
Mathlib's independent-tuple count in each fiber. Bound the target by all
ambient tuples and cancel the positive normalization.

```lean
RhoFloor.Track88.volume_quarter : ∀ (d : ℕ), 1 / 4 < RhoFloor.Track88.volume d
RhoFloor.Track88.frame_ratio : ∀ (d : ℕ), ↑(RhoFloor.Track88.frames d) = (2 ^ d) ^ d * RhoFloor.Track88.volume d
@RhoFloor.Track88.recover_direction : ∀ {n d : ℕ}
  (p : (U : RhoFloor.Track88.Directions n d) × RhoFloor.Track88.Bases U),
  Submodule.span RhoFloor.Track74.F (Set.range (RhoFloor.Track88.ambient p)) = ↑p.fst
@RhoFloor.Track88.basis_injection : ∀ {n d : ℕ}, Function.Injective RhoFloor.Track88.ambient
@RhoFloor.Track88.direction_bound : ∀ {n d : ℕ},
  d ≤ n → Nat.card (RhoFloor.Track88.Directions n d) ≤ 4 * 2 ^ (d * (n - d))
```

## [Graphs](../../../RhoFloor/Frontier/Track88Graphs.lean)

**2D.** Coefficients indexed by two-subsets give homogeneous quadratics.
Evaluating at the point with exactly that support recovers the coefficient,
since no different two-subset is contained in it. Equality of graphs gives
equality of outputs at each input and hence equality of all coefficients.
Choose a code for each graph and compare finite cardinalities. The growth
lemma uses n ≥ 2048 and a = floor(n/2) to bound n³ by 64 times the graph
exponent, then bounds the terminal binomial by a square and absorbs the
quadratic and mixed terms.

```lean
@RhoFloor.Track88.homogeneous_degree : ∀ {a : ℕ} (c : RhoFloor.Track88.Pairs a → RhoFloor.Track74.F),
  RhoFloor.Track74.Deg 2 (RhoFloor.Track88.homogeneous c)
@RhoFloor.Track88.recover_pair : ∀ {a : ℕ} (c : RhoFloor.Track88.Pairs a → RhoFloor.Track74.F)
  (s : RhoFloor.Track88.Pairs a), (RhoFloor.Track88.homogeneous c fun i => if i ∈ ↑s then 1 else 0) = c s
@RhoFloor.Track88.graph_injection : ∀ {a n : ℕ}, Function.Injective RhoFloor.Track88.mqGraph
RhoFloor.Track88.graph_count : ∀ (a b h : ℕ)
  (decode : RhoFloor.Track88.TranscriptCode (a + b) h → RhoFloor.Track74.Cube a × RhoFloor.Track74.Cube b → Prop),
  (∀ (c : Fin b → RhoFloor.Track88.Pairs a → RhoFloor.Track74.F), ∃ w, decode w = RhoFloor.Track88.mqGraph c) →
    b * a.choose 2 ≤ RhoFloor.Track88.graphBits (a + b) h
@RhoFloor.Track88.graph_growth : ∀ {a n h : ℕ},
  2048 ≤ n → a = n / 2 → (n - a) * a.choose 2 ≤ RhoFloor.Track88.graphBits n h → n ^ 3 ≤ 2048 * h ^ 2
```

## [Joins](../../../RhoFloor/Frontier/Track88Joins.lean)

**1A.** Exchange the input and mask sums in inversion. For a nonempty
residual support the field polynomial has coefficient one at a selected
index and degree at most m−1. Track 74 evaluates the inner character
average as its root indicator. The empty support gives one. Split the
alternating subset sum at a fresh index for the coefficient recurrence.
It telescopes under summation. For nonempty sets subtract two top values
in [0,1], whose difference has modulus at most one. There are 2^(j−1)
such contributions. Summing 2^j over all subsets gives 3^q. Subtract
the empty term, divide by two and apply the triangle inequality with an
exact empty join.

```lean
@RhoFloor.Track88.score_walsh : ∀ {m n : ℕ} (G : RhoFloor.Track74.Cube m → ℝ)
  (Q : RhoFloor.Track74.Cube n → RhoFloor.Track74.Cube m),
  ∑ x, G (Q x) = ∑ a, RhoFloor.Track74.hat G a * ∑ x, RhoFloor.Track74.chi a (Q x)
@RhoFloor.Track88.dense_powering : ∀ {m : ℕ} {K : Type} [inst : Field K] [inst_1 : Fintype K] [DecidableEq K]
  (φ : K →+ RhoFloor.Track74.F) {b : K},
  φ b = 1 →
    ∀ (t : Finset (Fin m)),
      have v := Finset.univ.expect fun s => RhoFloor.Track74.sign (∑ i ∈ t, RhoFloor.Track74.powering m φ s i);
      have z := if t = ∅ then 1 else 0;
      z ≤ v ∧ v ≤ z + ↑(m - 1) / ↑(Fintype.card K)
@RhoFloor.Track88.coeff_step : ∀ {ι : Type} [inst : DecidableEq ι] (g : Finset ι → ℝ) {s : Finset ι} {i : ι},
  i ∉ s →
    RhoFloor.Track88.coeff g (insert i s) =
      RhoFloor.Track88.coeff (fun t => g (insert i t)) s - RhoFloor.Track88.coeff g s
@RhoFloor.Track88.join_inversion : ∀ {ι : Type} [DecidableEq ι] (g : Finset ι → ℝ) (s : Finset ι),
  ∑ t ∈ s.powerset, RhoFloor.Track88.coeff g t = g s
@RhoFloor.Track88.join_norm : ∀ {ι : Type} [inst : DecidableEq ι] (g : Finset ι → ℝ),
  (∀ (t : Finset ι), |g t - 1 / 2| ≤ 1 / 2) →
    ∀ (s : Finset ι), (∑ t ∈ s.powerset, if t = ∅ then 0 else |RhoFloor.Track88.coeff g t|) ≤ (3 ^ s.card - 1) / 2
@RhoFloor.Track88.hybrid_error : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (g A B : Finset ι → ℝ),
  (∀ (t : Finset ι), |g t - 1 / 2| ≤ 1 / 2) →
    ∀ {η : ℝ},
      0 ≤ η →
        A ∅ = B ∅ →
          (∀ t ∈ s.powerset, |A t - B t| ≤ η) →
            |∑ t ∈ s.powerset, RhoFloor.Track88.coeff g t * A t - ∑ t ∈ s.powerset, RhoFloor.Track88.coeff g t * B t| ≤
              (3 ^ s.card - 1) / 2 * η
RhoFloor.Track88.three_joins : ∀ (η : ℝ), 2 ^ 3 - 1 = 7 ∧ (3 ^ 3 - 1) / 2 * η = 13 * η
```

## [Leaves](../../../RhoFloor/Frontier/Track88Leaves.lean)

**2A and 2D.** In a continuation of positive degree, restricting its
last-coordinate derivative to the zero slice saves one degree. Multiply
that derivative by the substituted quadratic and add the zero slice.
Iterate this for chains of arbitrary terminal degree and Track 74 helpers.
A decision-tree fork combines two subfunctions by one affine selector.
Alternatively multiply each terminal by its k path factors. The retained
gate statement concerns equality throughout the current slice. For the
count, each input contributes in one query branch and at one transcript.
The explicit four-point computation shows what goes wrong if the gate
constraint is dropped.

```lean
@RhoFloor.Track88.eliminate_gate : ∀ {V : Type} [inst : AddCommGroup V] {d : ℕ}
  (p : V × RhoFloor.Track74.F → RhoFloor.Track74.F),
  RhoFloor.Track74.Deg d p →
    ∀ {q : V → RhoFloor.Track74.F}, RhoFloor.Track74.Deg 2 q → RhoFloor.Track74.Deg (d + 1) fun x => p (x, q x)
@RhoFloor.Track88.chain_degree : ∀ {V : Type} [inst : AddCommGroup V] {k d : ℕ} {f : V → RhoFloor.Track74.F},
  RhoFloor.Track88.Chain V k d f → RhoFloor.Track74.Deg (d + k) f
@RhoFloor.Track88.helpers_degree : ∀ {V : Type} [inst : AddCommGroup V] {k : ℕ} {f : V → RhoFloor.Track74.F},
  RhoFloor.Track74.Helpers k f → RhoFloor.Track74.Deg (2 + k) f
@RhoFloor.Track88.tree_budget : ∀ {n k : ℕ} {f : RhoFloor.Track74.Cube n → RhoFloor.Track74.F} {l : ℕ},
  RhoFloor.Track88.Tree k f l → l ≤ 2 ^ k ∧ RhoFloor.Track74.Deg (k + 2) f
@RhoFloor.Track88.path_degree : ∀ {n k : ℕ} {I : Type} [inst : Fintype I]
  (q : I → RhoFloor.Track74.Cube n → RhoFloor.Track74.F) (a : I → Fin k → RhoFloor.Track74.Cube n → RhoFloor.Track74.F),
  (∀ (i : I), RhoFloor.Track74.Deg 2 (q i)) →
    (∀ (i : I) (j : Fin k), RhoFloor.Track74.Deg 1 (a i j)) →
      RhoFloor.Track74.Deg (k + 2) fun x => ∑ i, (∏ j, a i j x) * q i x
@RhoFloor.Track88.retain_gate : ∀ {X : Type} (S : Set X) (wire L R affine : X → RhoFloor.Track74.F),
  (∀ x ∈ S, L x * R x = affine x) → {x | x ∈ S ∧ wire x = L x * R x} = {x | x ∈ S ∧ wire x = affine x}
@RhoFloor.Track88.extended_count : ∀ {k : ℕ} {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (H : X → Y)
  (query : X → Y → RhoFloor.Track74.Cube k) (kept : RhoFloor.Track74.Cube k → X → Y → Prop)
  [inst_2 : (a : RhoFloor.Track74.Cube k) → (x : X) → (y : Y) → Decidable (kept a x y)],
  (∀ (a : RhoFloor.Track74.Cube k) (x : X) (y : Y), kept a x y ↔ query x y = a ∧ y = H x) →
    ∀ (out : X → Y → ℕ), (∑ a, ∑ x, ∑ y, if kept a x y then out x y else 0) = ∑ x, out x (H x)
RhoFloor.Track88.dropped_wire : {p | p.1 * p.2 = 0}.card = 3 ∧
  Fintype.card (RhoFloor.Track74.F × RhoFloor.Track74.F) = 4 ∧
    ¬∀ (x y z : RhoFloor.Track74.F × RhoFloor.Track74.F),
        x.1 * x.2 = 0 → y.1 * y.2 = 0 → z.1 * z.2 = 0 → (x + y + z).1 * (x + y + z).2 = 0
```

## [Local](../../../RhoFloor/Frontier/Track88Local.lean)

**1D.** Induct on the number of factors for the degree of a product.
Apply it to complements of the parity tests. A nonzero vector has zero
mean character, so exactly half the masks miss. The bad tuples are maps
into that half-set. For the supplied local failure sets, union bound over
gate indices, sum over inputs, and exchange the order of the two finite
sums to obtain a fixed choice of coins. The zero-gate case is separate.
Write fv as pv plus the error times v and bound the dimension of the
submodule sum. This is finite degree and error accounting. A circuit
application must supply the stated local bounds and layer recurrence.

```lean
@RhoFloor.Track88.product_degree : ∀ {d : ℕ} {X I : Type} [inst : AddCommGroup X] (s : Finset I)
  (f : I → X → RhoFloor.Track74.F),
  (∀ (i : I), RhoFloor.Track74.Deg d (f i)) → RhoFloor.Track74.Deg (d * s.card) fun x => ∏ i ∈ s, f i x
@RhoFloor.Track88.local_degree : ∀ {n m d t : ℕ} (P : Fin m → RhoFloor.Track74.Cube n → RhoFloor.Track74.F),
  (∀ (i : Fin m), RhoFloor.Track74.Deg d (P i)) →
    ∀ (A : Fin t → RhoFloor.Track74.Cube m),
      RhoFloor.Track74.Deg (d * t) fun x => RhoFloor.Track88.orTest A fun i => P i x
@RhoFloor.Track88.local_failure : ∀ {m : ℕ} (t : ℕ) (x : RhoFloor.Track74.Cube m),
  x ≠ 0 → 2 ^ t * {A | RhoFloor.Track88.orTest A x = 0}.card = Fintype.card (Fin t → RhoFloor.Track74.Cube m)
@RhoFloor.Track88.freeze_coins : ∀ {X R : Type} [inst : Fintype X] [inst_1 : Fintype R] [Nonempty R] (s t : ℕ)
  (bad : X → R → Finset (Fin s)),
  32 * s ≤ 2 ^ t →
    (∀ (x : X) (i : Fin s), 2 ^ t * {r | i ∈ bad x r}.card ≤ Fintype.card R) →
      ∃ r, 32 * {x | bad x r ≠ ∅}.card ≤ Fintype.card X
@RhoFloor.Track88.rank_ceiling : ∀ {n d t : ℕ} {f p : RhoFloor.Track74.Cube n → RhoFloor.Track74.F},
  RhoFloor.Track74.Deg t p →
    ∀ (E : Submodule RhoFloor.Track74.F (RhoFloor.Track74.Cube n → RhoFloor.Track74.F)),
      (∀ v ∈ RhoFloor.Track88.low n d, (f - p) * v ∈ E) →
        Module.finrank RhoFloor.Track74.F ↥(RhoFloor.Track88.augmented (RhoFloor.Track88.low n d) f) ≤
          Module.finrank RhoFloor.Track74.F ↥(RhoFloor.Track88.low n (d + t)) + Module.finrank RhoFloor.Track74.F ↥E
```

## [Lower](../../../RhoFloor/Frontier/Track88Lower.lean)

**2D.** Unroll each helper as two affine forms on the enlarged space.
Insert its new value ahead of the remaining trace and compose the tail
with the coordinate reassociation. The terminal remains quadratic. Identify
the extended space by a linear equivalence with a cube. The descriptions
allow all pairs of affine forms and all quadratic terminals. This overcount
still has exactly the bit budget from Graphs by the dimension calculation
in Ball. If every graph had such a presentation, choosing codes would force
the counting inequality. Its contrapositive gives the explicit hard graph
for the displayed range of n and h.

```lean
@RhoFloor.Track88.transcript : ∀ {V : Type} [inst : AddCommGroup V] {f : V → RhoFloor.Track74.F} {h : ℕ},
  RhoFloor.Track74.Helpers h f →
    ∃ A B q,
      (∀ (i : Fin h), RhoFloor.Track74.Deg 1 (A i)) ∧
        (∀ (i : Fin h), RhoFloor.Track74.Deg 1 (B i)) ∧
          RhoFloor.Track74.Deg 2 q ∧
            ∀ (x : V), f x = 1 ↔ ∃ y, q (x, y) = 1 ∧ ∀ (i : Fin h), y i = A i (x, y) * B i (x, y)
RhoFloor.Track88.graph_floor : ∀ (a b h : ℕ),
  (∀ (c : Fin b → RhoFloor.Track88.Pairs a → RhoFloor.Track74.F),
      ∃ f,
        RhoFloor.Track74.Helpers h f ∧
          ∀ (x : RhoFloor.Track74.Cube a × RhoFloor.Track74.Cube b), f x = 1 ↔ RhoFloor.Track88.mqGraph c x) →
    b * a.choose 2 ≤ RhoFloor.Track88.graphBits (a + b) h
RhoFloor.Track88.hard_graph : ∀ (n h : ℕ),
  2048 ≤ n →
    2048 * h ^ 2 < n ^ 3 →
      ∃ c,
        ¬∃ f,
            RhoFloor.Track74.Helpers h f ∧
              ∀ (x : RhoFloor.Track74.Cube (n / 2) × RhoFloor.Track74.Cube (n - n / 2)),
                f x = 1 ↔ RhoFloor.Track88.mqGraph c x
```

## [Masks](../../../RhoFloor/Frontier/Track88Masks.lean)

**2B.** A dual vector on the direction specified by its basis coordinates
extends to the full space. Thus every pair of restricted vectors has a
lift. On the successful prefix, add a lift at the current gate. Earlier
tests stay fixed by the past-dependence condition, and the new restriction
changes by the desired pair. This identifies the prefix with the product of
all pairs and the zero fiber. The inverse shifts by the same lift in
characteristic two. Apply the abstract union bound separately at every
direction and translate. Fixed affine combinations of already linearized
predecessors enter through the supplied offsets.

```lean
@RhoFloor.Track88.restrict_onto : ∀ {n d : ℕ} (U : RhoFloor.Track88.Directions n d),
  Function.Surjective ⇑(RhoFloor.Track88.restrictMask U)
@RhoFloor.Track88.fresh_masks : ∀ {n d h : ℕ} (U : RhoFloor.Track88.Directions n d)
  (offset : ℕ → RhoFloor.Track88.Masks n h → RhoFloor.Track74.Cube d × RhoFloor.Track74.Cube d),
  (∀ (i : ℕ) (x y : RhoFloor.Track88.Masks n h), (∀ (j : Fin h), ↑j < i → x j = y j) → offset i x = offset i y) →
    have x := RhoFloor.Track88.maskSpace n h;
    RhoFloor.Track88.Fresh h (RhoFloor.Track88.triangular U offset)
@RhoFloor.Track88.random_union : ∀ {n d h : ℕ},
  d ≤ n →
    ∀
      (offset :
        RhoFloor.Track88.FlatIndex n d →
          ℕ → RhoFloor.Track88.Masks n h → RhoFloor.Track74.Cube d × RhoFloor.Track74.Cube d),
      (∀ (p : RhoFloor.Track88.FlatIndex n d) (i : ℕ) (x y : RhoFloor.Track88.Masks n h),
          (∀ (j : Fin h), ↑j < i → x j = y j) → offset p i x = offset p i y) →
        have x := RhoFloor.Track88.maskSpace n h;
        have event := fun p => RhoFloor.Track88.alive (RhoFloor.Track88.triangular p.1 (offset p)) h;
        ↑(Finset.univ.biUnion event).card / ↑(Fintype.card (RhoFloor.Track88.Masks n h)) ≤
          4 * 2 ^ ((n - d) * (d + 1)) * ((3 * 2 ^ d - 2) / 4 ^ d) ^ h
```

## [Means](../../../RhoFloor/Frontier/Track88Means.lean)

**3A and 3B.** The eight entries are u, v, z, w and the four indicated
pair XOR means. Apply the coefficient estimate to these entries, exchange
the linear form and expectation, and instantiate the finite simulation.
Direct triple estimation uses the ordinary sum of L errors. The padding
inequality charges polynomially many calls and converts a saving of
a+b+2 powers of N to two powers of m under the stated padding bound.

```lean
@RhoFloor.Track88.eight_means : ∀ {R : Type} [inst : Fintype R] (u v w z : R → RhoFloor.Track74.F) (s : Fin 8 → ℝ)
  (η : ℝ),
  (∀ (i : Fin 8), |s i - RhoFloor.Track88.means u v w z i| ≤ η) →
    |RhoFloor.Track88.readCost s - Finset.univ.expect fun r => RhoFloor.Track88.penalty (u r) (v r) (w r) (z r)| ≤ 6 * η
@RhoFloor.Track88.pair_verifier : ∀ {L : ℕ} {R : Type} [inst : Fintype R] {P : Type},
  0 < L →
    ∀ (yes : Prop) (u v w z : P → Fin L → R → RhoFloor.Track74.F),
      (yes → ∃ p, (∀ (j : Fin L) (r : R), u p j r * v p j r * w p j r = 0) ∧ z p = fun j r => u p j r * v p j r) →
        ∀ (reject : P → R → RhoFloor.Track74.F),
          (∀ (p : P) (r : R), reject p r = 1 → ∃ j, u p j r * v p j r * w p j r = 1) →
            (¬yes → ∀ (p : P), 1 / 2 ≤ Finset.univ.expect fun r => RhoFloor.Track88.val (reject p r)) →
              ∀ (s : P → Fin L → Fin 8 → ℝ),
                (∀ (p : P) (j : Fin L) (i : Fin 8),
                    |s p j i - RhoFloor.Track88.means (u p j) (v p j) (w p j) (z p j) i| ≤ 1 / (48 * ↑L)) →
                  Fintype.card (Fin L × Fin 8) = 8 * L ∧ (yes ↔ ∃ p, ∑ j, RhoFloor.Track88.readCost (s p j) < 1 / 4)
@RhoFloor.Track88.direct_error : ∀ {L : ℕ},
  0 < L → ∀ (s a : Fin L → ℝ), (∀ (j : Fin L), |s j - a j| ≤ 1 / (8 * ↑L)) → |∑ j, s j - ∑ j, a j| ≤ 1 / 8
RhoFloor.Track88.clock_padding : ∀ (m N a b cost calls : ℕ),
  0 < m → m ≤ N → 2 ^ (N - m) ≤ m ^ a → calls ≤ m ^ b → cost * N ^ (a + b + 2) ≤ 2 ^ N → cost * calls * m ^ 2 ≤ 2 ^ m
```

## [Obstruction](../../../RhoFloor/Frontier/Track88Obstruction.lean)

**2B.** With first part zero every second part qualifies. Otherwise just
zero and the first part qualify. Multiply the direction count by the
translation count. The uniform-coordinate equivalence counts successful
fibers even when the prefix is empty. The prefix recursion multiplies by
the dependent-pair fraction. Bound the union by the sum of these counts
and divide by the size of the nonempty probability space. If every leaf
covers at most 2^(d−1) points, coverage implies the stated leaf floor.
No counting lower bound follows for methods that avoid this transcript.

```lean
RhoFloor.Track88.dependent_count : ∀ (d : ℕ), (RhoFloor.Track88.dependentPairs d).card + 2 = 3 * 2 ^ d
@RhoFloor.Track88.flat_budget : ∀ {n d : ℕ},
  d ≤ n → Nat.card (RhoFloor.Track88.FlatIndex n d) ≤ 4 * 2 ^ ((n - d) * (d + 1))
@RhoFloor.Track88.uniform_coordinates : ∀ {d : ℕ} {Ω T : Type} [Fintype T] (S : Finset Ω)
  (u : Ω → RhoFloor.Track74.Cube d × RhoFloor.Track74.Cube d)
  (e : ↥S ≃ (RhoFloor.Track74.Cube d × RhoFloor.Track74.Cube d) × T),
  (∀ (x : ↥S), u ↑x = (e x).1) →
    ∀ (s : Finset (RhoFloor.Track74.Cube d × RhoFloor.Track74.Cube d)), {x ∈ S | u x ∈ s}.card * 4 ^ d = S.card * s.card
@RhoFloor.Track88.prefix_probability : ∀ {d : ℕ} {Ω : Type} [inst : Fintype Ω]
  (draw : ℕ → Ω → RhoFloor.Track74.Cube d × RhoFloor.Track74.Cube d) (h : ℕ),
  RhoFloor.Track88.Fresh h draw →
    ↑(RhoFloor.Track88.alive draw h).card = ↑(Fintype.card Ω) * ((3 * 2 ^ d - 2) / 4 ^ d) ^ h
@RhoFloor.Track88.flat_union : ∀ {n d : ℕ} {Ω : Type} [inst : Fintype Ω] [Nonempty Ω],
  d ≤ n →
    ∀ (draw : RhoFloor.Track88.FlatIndex n d → ℕ → Ω → RhoFloor.Track74.Cube d × RhoFloor.Track74.Cube d) (h : ℕ),
      (∀ (i : RhoFloor.Track88.FlatIndex n d), RhoFloor.Track88.Fresh h (draw i)) →
        ↑(Finset.univ.biUnion fun i => RhoFloor.Track88.alive (draw i) h).card / ↑(Fintype.card Ω) ≤
          4 * 2 ^ ((n - d) * (d + 1)) * ((3 * 2 ^ d - 2) / 4 ^ d) ^ h
@RhoFloor.Track88.leaf_floor : ∀ {n d : ℕ}, 1 ≤ d → d ≤ n → ∀ (l : ℕ), 2 ^ n ≤ l * 2 ^ (d - 1) → 2 ^ (n - d + 1) ≤ l
```

## [Penalty](../../../RhoFloor/Frontier/Track88Penalty.lean)

**3A.** Exhaust the binary cases for dominance, canonical attainment and
XOR expansion. The absolute coefficients before division sum to twelve.
Applying both sides of the eight error intervals gives the per-clause
bound. Linearity commutes the score with expectation. Perfect completeness
uses the canonical responses. For soundness, one violated clause contributes
at least one on a rejected seed and all others are nonnegative. Sum and
average, then use L positive to derive the 1/8 error and strict 1/4 decision.
A unary auxiliary minimizer at (0,0,1) minimizes the same auxiliary term for
all inputs. The four equalities at w = 1 contradict their mixed difference.

```lean
RhoFloor.Track88.dominance : ∀ (u v w z : RhoFloor.Track74.F),
  RhoFloor.Track88.val (u * v * w) ≤ RhoFloor.Track88.penalty u v w z ∧
    RhoFloor.Track88.penalty u v w (u * v) = RhoFloor.Track88.val (u * v * w) ∧
      RhoFloor.Track88.penalty u v w z =
        RhoFloor.Track88.linearCost (RhoFloor.Track88.val u) (RhoFloor.Track88.val v) (RhoFloor.Track88.val z)
          (RhoFloor.Track88.val w) (RhoFloor.Track88.val (u + v)) (RhoFloor.Track88.val (u + z))
          (RhoFloor.Track88.val (v + z)) (RhoFloor.Track88.val (z + w))
@RhoFloor.Track88.perturbation : ∀ {a b c d e f g h A B C D E F' G H η : ℝ},
  |A - a| ≤ η →
    |B - b| ≤ η →
      |C - c| ≤ η →
        |D - d| ≤ η →
          |E - e| ≤ η →
            |F' - f| ≤ η →
              |G - g| ≤ η →
                |H - h| ≤ η →
                  |RhoFloor.Track88.linearCost A B C D E F' G H - RhoFloor.Track88.linearCost a b c d e f g h| ≤ 6 * η
@RhoFloor.Track88.penalty_mean : ∀ {R : Type} [inst : Fintype R] (u v w z : R → RhoFloor.Track74.F),
  (Finset.univ.expect fun r => RhoFloor.Track88.penalty (u r) (v r) (w r) (z r)) =
    RhoFloor.Track88.linearCost (Finset.univ.expect fun r => RhoFloor.Track88.val (u r))
      (Finset.univ.expect fun r => RhoFloor.Track88.val (v r)) (Finset.univ.expect fun r => RhoFloor.Track88.val (z r))
      (Finset.univ.expect fun r => RhoFloor.Track88.val (w r))
      (Finset.univ.expect fun r => RhoFloor.Track88.val (u r + v r))
      (Finset.univ.expect fun r => RhoFloor.Track88.val (u r + z r))
      (Finset.univ.expect fun r => RhoFloor.Track88.val (v r + z r))
      (Finset.univ.expect fun r => RhoFloor.Track88.val (z r + w r))
@RhoFloor.Track88.perfect : ∀ {R : Type} [inst : Fintype R] {L : ℕ} (u v w : Fin L → R → RhoFloor.Track74.F),
  (∀ (j : Fin L) (r : R), u j r * v j r * w j r = 0) → (RhoFloor.Track88.total u v w fun j r => u j r * v j r) = 0
@RhoFloor.Track88.sound : ∀ {R : Type} [inst : Fintype R] {L : ℕ} (u v w z : Fin L → R → RhoFloor.Track74.F)
  (reject : R → RhoFloor.Track74.F),
  (∀ (r : R), reject r = 1 → ∃ j, u j r * v j r * w j r = 1) →
    (1 / 2 ≤ Finset.univ.expect fun r => RhoFloor.Track88.val (reject r)) → 1 / 2 ≤ RhoFloor.Track88.total u v w z
@RhoFloor.Track88.summed_error : ∀ {L : ℕ} (a b : Fin L → ℝ) {η : ℝ},
  (∀ (i : Fin L), |a i - b i| ≤ 6 * η) → |∑ i, a i - ∑ i, b i| ≤ 6 * ↑L * η
@RhoFloor.Track88.threshold : ∀ {L : ℕ},
  0 < L →
    ∀ {c r : ℝ}, |r - c| ≤ 6 * ↑L * (1 / (48 * ↑L)) → |r - c| ≤ 1 / 8 ∧ (c = 0 → r < 1 / 4) ∧ (1 / 2 ≤ c → ¬r < 1 / 4)
@RhoFloor.Track88.unary_impossible : ∀ {Z : Type} (a b c : RhoFloor.Track74.F → ℝ) (d : Z → ℝ),
  ¬∀ (u v w : RhoFloor.Track74.F), IsLeast (Set.range fun z => a u + b v + c w + d z) (RhoFloor.Track88.val (u * v * w))
```

## [Rank](../../../RhoFloor/Frontier/Track88Rank.lean)

**1D.** A coordinate translation increases weight by at most one. If a
degree-d table is zero on the lower ball, apply induction to each coordinate
difference and then sum the single-coordinate translations to reach every
point. Translate by the all-ones vector for the opposite ball. Thus
multiplication by majority is injective on the low space, and its image
has zero intersection with that space. For density, pair f with f+majority.
The two augmented spaces intersect in at least V and their sum contains
the majority augmentation. The dimension formula gives the threshold on
at least one side, and translation permutes the full truth-table space.

```lean
@RhoFloor.Track88.ball_injective : ∀ {n d : ℕ} {f : RhoFloor.Track74.Cube n → RhoFloor.Track74.F},
  RhoFloor.Track74.Deg d f → (∀ (x : RhoFloor.Track74.Cube n), RhoFloor.Track88.weight x ≤ d → f x = 0) → f = 0
@RhoFloor.Track88.majority_rank : ∀ {n d : ℕ},
  2 * d < n →
    Module.finrank RhoFloor.Track74.F ↥(RhoFloor.Track88.augmented (RhoFloor.Track88.low n d) RhoFloor.Track88.maj) =
      2 * Module.finrank RhoFloor.Track74.F ↥(RhoFloor.Track88.low n d)
@RhoFloor.Track88.rank_density : ∀ {n d : ℕ},
  2 * d < n →
    have V := RhoFloor.Track88.low n d;
    let good := fun f =>
      3 * Module.finrank RhoFloor.Track74.F ↥V ≤
        2 * Module.finrank RhoFloor.Track74.F ↥(RhoFloor.Track88.augmented V f);
    Fintype.card (RhoFloor.Track74.Cube n → RhoFloor.Track74.F) ≤ 2 * (Finset.filter good Finset.univ).card
```

## [Residue](../../../RhoFloor/Frontier/Track88Residue.lean)

**1E.** Work in ZMod 3 for the residue comparison, so subtraction is
cyclic. Splitting at the first bit gives the two shifted counts, whose
parities satisfy a three-state recurrence from the one-bit base. For
positive n choose a residue avoiding zero and use the odd fibers of the
pair route. For the fourth-root calculation use the real cosine values
1, 0, −1, 0. Splitting the cube rotates the pair of consecutive sums by
a signed quarter turn and adds the old pair. This doubles the energy and
alternates equal squares with a zero product.

```lean
@RhoFloor.Track88.wt_step : ∀ {n k : ℕ} (x : RhoFloor.Track74.Cube n) (a : RhoFloor.Track74.F),
  RhoFloor.Track88.wt (RhoFloor.Track88.push a x) = (if a = 0 then 0 else 1) + RhoFloor.Track88.wt x
RhoFloor.Track88.residue_parity : ∀ (m : ℕ),
  0 < m → ∀ (a : ZMod 3), ∑ x, RhoFloor.Track88.modThree a x = if ↑m - 2 * a = 0 then 0 else 1
RhoFloor.Track88.modular_witness : ∀ (n m : ℕ),
  0 < n →
    m = (n + 1) / 2 →
      2 * m ≤ n + 1 ∧
        ∃ Q a,
          RhoFloor.Track88.QuadraticList Q ∧
            ↑m - 2 * a ≠ 0 ∧ ∀ (d : ℕ), RhoFloor.Track74.Deg d (RhoFloor.Track88.modThree a ∘ Q) → n ≤ d
@RhoFloor.Track88.chi_step : ∀ {n : ℕ} (a : RhoFloor.Track74.Cube (n + 1)) (b : RhoFloor.Track74.F)
  (x : RhoFloor.Track74.Cube n),
  RhoFloor.Track74.chi a (RhoFloor.Track88.push b x) =
    RhoFloor.Track74.sign (a 0 * b) * RhoFloor.Track74.chi (RhoFloor.Track88.drop a) x
RhoFloor.Track88.wave_flip : ∀ (i : ZMod 4), RhoFloor.Track88.wave (i + 2) = -RhoFloor.Track88.wave i
@RhoFloor.Track88.wave_step : ∀ {n : ℕ} (a : RhoFloor.Track74.Cube (n + 1)) (r : ZMod 4),
  RhoFloor.Track88.spectrum a r =
    RhoFloor.Track88.spectrum (RhoFloor.Track88.drop a) r +
      RhoFloor.Track74.sign (a 0) * RhoFloor.Track88.spectrum (RhoFloor.Track88.drop a) (r + 1)
@RhoFloor.Track88.quarter_energy : ∀ {n : ℕ} (a : RhoFloor.Track74.Cube n) (r : ZMod 4),
  RhoFloor.Track88.spectrum a r ^ 2 + RhoFloor.Track88.spectrum a (r + 1) ^ 2 = 2 ^ n ∧
    if n % 2 = 1 then RhoFloor.Track88.spectrum a r ^ 2 = RhoFloor.Track88.spectrum a (r + 1) ^ 2
    else RhoFloor.Track88.spectrum a r * RhoFloor.Track88.spectrum a (r + 1) = 0
```

## [Routing](../../../RhoFloor/Frontier/Track88Routing.lean)

**2A.** Affine precomposition preserves every test and leaf. Fix all but
one input by successive tests, leaving a unary terminal. Choose the smaller
of this depth and the helper construction. For extended cuts induct in the
supplied gate order. Agreement is required only after the earlier replacement
equations hold. Track 74 supplies a unique trace for the actual equations.
Partition that solution set by query answers to obtain the final count.

```lean
@RhoFloor.Track88.route_tree : ∀ {n k l m : ℕ} {f : RhoFloor.Track74.Cube m → RhoFloor.Track74.F},
  RhoFloor.Track88.Tree k f l →
    ∀ {r : RhoFloor.Track74.Cube n → RhoFloor.Track74.Cube m},
      RhoFloor.Track74.Aff r → RhoFloor.Track88.Tree k (f ∘ r) l
RhoFloor.Track88.bit_leaves : ∀ (n : ℕ) (f : RhoFloor.Track74.Cube (n + 1) → RhoFloor.Track74.F),
  ∃ l, RhoFloor.Track88.Tree n f l
@RhoFloor.Track88.adaptive_min : ∀ {n h : ℕ} {f : RhoFloor.Track74.Cube (n + 1) → RhoFloor.Track74.F},
  RhoFloor.Track74.Helpers h f → ∃ l, RhoFloor.Track88.Tree (min h n) f l ∧ l ≤ 2 ^ min h n
@RhoFloor.Track88.retained_sequence : ∀ {k h : ℕ} {X : Type} (query : X → RhoFloor.Track74.Cube k)
  (a : RhoFloor.Track74.Cube k) (realGate replacement : Fin h → X → Prop),
  (∀ (i : Fin h) (x : X), query x = a → (∀ j < i, replacement j x) → (realGate i x ↔ replacement i x)) →
    ∀ (x : X), (query x = a ∧ ∀ (i : Fin h), realGate i x) ↔ query x = a ∧ ∀ (i : Fin h), replacement i x
@RhoFloor.Track88.extended_solver : ∀ {n k h : ℕ} {p : RhoFloor.Track74.Cube n → RhoFloor.Track74.F},
  RhoFloor.Track74.Helpers h p →
    ∀ (query : RhoFloor.Track74.Cube n × RhoFloor.Track74.Cube h → RhoFloor.Track74.Cube k),
      ∃ Q,
        (∀ (i : Fin (h + 1)), RhoFloor.Track74.Deg 2 (Q i)) ∧
          ∀ (R : RhoFloor.Track74.Cube k → Fin (h + 1) → RhoFloor.Track74.Cube n × RhoFloor.Track74.Cube h → Prop)
            [inst :
              (a : RhoFloor.Track74.Cube k) →
                (i : Fin (h + 1)) → (z : RhoFloor.Track74.Cube n × RhoFloor.Track74.Cube h) → Decidable (R a i z)],
            (∀ (a : RhoFloor.Track74.Cube k) (i : Fin (h + 1)) (z : RhoFloor.Track74.Cube n × RhoFloor.Track74.Cube h),
                query z = a → (∀ j < i, R a j z) → (Q i z = 0 ↔ R a i z)) →
              ∑ a, {z | query z = a ∧ ∀ (i : Fin (h + 1)), R a i z}.card = RhoFloor.Track74.sat Finset.univ p
```

## [Scores](../../../RhoFloor/Frontier/Track88Scores.lean)

**1B and 1C.** Exchange finite sums and use the Walsh kernel to enforce
the dense list. In the separated score formula the bucket labels range
over the image of L. Exchanging the label and input sums leaves only the
correct label at each input. With three edges, expand the diagonal of the
matrix product. Integer powers add the scores and the signed factors multiply.
The centered digit is unique on the stated half-open interval. Expand the
seven products without commuting blocks. Raising 7 to 125 gives the strict
comparison with 2^351. The endpoint equality after division by three and
addition of 6/100 thus gives a strict upper bound of 0.996. An affine route
preserves the upper degree bound. Selecting the identity route preserves
a full-degree point indicator regardless of the other two routes.

```lean
@RhoFloor.Track88.enforce_dense : ∀ {b : ℕ} {X : Type} [inst : Fintype X] (D : X → RhoFloor.Track74.Cube b)
  (G : RhoFloor.Track74.Cube b → X → ℝ),
  2 ^ b * ∑ x, G (D x) x = ∑ z, ∑ a, RhoFloor.Track74.chi a z * ∑ x, RhoFloor.Track74.chi a (D x) * G z x
@RhoFloor.Track88.split_walsh : ∀ {k : ℕ} {S Y : Type} [inst : AddCommMonoid S] [inst_1 : DecidableEq S]
  [inst_2 : Fintype Y] (L : RhoFloor.Track74.Cube k → S) (R : Y → S) (P : RhoFloor.Track74.Cube k → RhoFloor.Track74.F)
  (Q : Y → RhoFloor.Track74.F) (B : Y → RhoFloor.Track74.Cube k) (G : S → ℝ),
  ∑ y, ∑ u, RhoFloor.Track74.sign (P u + RhoFloor.Track74.dot (B y) u + Q y) * G (L u + R y) =
    ∑ y,
      RhoFloor.Track74.sign (Q y) *
        ∑ t ∈ Finset.image L Finset.univ,
          (∑ u, (if L u = t then RhoFloor.Track74.sign (P u) else 0) * RhoFloor.Track74.chi (B y) u) * G (t + R y)
@RhoFloor.Track88.cyclic_trace : ∀ {I : Type} [inst : Fintype I] [DecidableEq I] (H : ℤ) (a b c : I → I → ℤ)
  (u v w : I → I → ℕ),
  have A := Matrix.of fun i j => a i j * H ^ u i j;
  have B := Matrix.of fun j k => b j k * H ^ v j k;
  have C := Matrix.of fun k i => c k i * H ^ w k i;
  (A * B * C).trace = ∑ i, ∑ k, ∑ j, a i j * b j k * c k i * H ^ (u i j + v j k + w k i)
RhoFloor.Track88.centered_digit : ∀ (a q H : ℤ), -H ≤ 2 * a → 2 * a < H → (a + H * q + H / 2) % H - H / 2 = a
@RhoFloor.Track88.strassen : ∀ {R : Type} [inst : Ring R] (a b c d e f g h : R),
  have p := (a + d) * (e + h);
  have q := (c + d) * e;
  have r := a * (f - h);
  have s := d * (g - e);
  have t := (a + b) * h;
  have u := (c - a) * (e + f);
  have v := (b - d) * (g + h);
  p + s - t + v = a * e + b * g ∧ r + t = a * f + b * h ∧ q + s = c * e + d * g ∧ p - q + r + u = c * f + d * h
RhoFloor.Track88.exponent_certificate : 7 ^ 125 < 2 ^ 351 ∧ 351 / 125 / 3 + 6 / 100 = 996 / 1000
@RhoFloor.Track88.projection_degree : ∀ {n k : ℕ} {Q : RhoFloor.Track74.Cube n → RhoFloor.Track74.F},
  RhoFloor.Track74.Deg 2 Q →
    ∀ {r : RhoFloor.Track74.Cube k → RhoFloor.Track74.Cube n}, RhoFloor.Track74.Aff r → RhoFloor.Track74.Deg 2 (Q ∘ r)
RhoFloor.Track88.identity_witness : ∀ (n : ℕ) (r s : RhoFloor.Track74.Cube n → RhoFloor.Track74.Cube n),
  ∃ f, ∀ (d : ℕ), (RhoFloor.Track74.Deg d fun x => (f x, f (r x), f (s x)).1) → n ≤ d
```

## [Sparse](../../../RhoFloor/Frontier/Track88Sparse.lean)

**1E.** Split the Boolean fourth-residue indicator into constant, parity
and cosine components. Orthogonality kills the first two at every interior
mask. Odd width gives the squared interior coefficient by the energy pair.
Apply Parseval to the difference and sum only outside the supplied support
and two endpoints. For the phase itself apply Parseval separately to the
two real coordinates and sum their errors. Both arguments require uniform
error on the free cube.

```lean
@RhoFloor.Track88.fourth_filter : ∀ {n : ℕ} (x : RhoFloor.Track74.Cube n),
  4 * RhoFloor.Track88.modFour x = 1 + RhoFloor.Track74.chi 1 x + 2 * RhoFloor.Track88.wave (RhoFloor.Track88.wt x)
@RhoFloor.Track88.mod_four_energy : ∀ {n : ℕ},
  n % 2 = 1 →
    ∀ (a : RhoFloor.Track74.Cube n), a ≠ 0 → a ≠ 1 → 8 * 2 ^ n * RhoFloor.Track74.hat RhoFloor.Track88.modFour a ^ 2 = 1
@RhoFloor.Track88.mod_four_obstruction : ∀ {n : ℕ},
  n % 2 = 1 →
    ∀ (g : RhoFloor.Track74.Cube n → ℝ) (s : Finset (RhoFloor.Track74.Cube n)) {ε : ℝ},
      (∀ (x : RhoFloor.Track74.Cube n), |RhoFloor.Track88.modFour x - g x| ≤ ε) →
        (∀ a ∉ s, RhoFloor.Track74.hat g a = 0) → (1 - 8 * ε ^ 2) * 2 ^ n - 2 ≤ ↑s.card
@RhoFloor.Track88.phase_four_obstruction : ∀ {n : ℕ} (g k : RhoFloor.Track74.Cube n → ℝ)
  (s : Finset (RhoFloor.Track74.Cube n)) {ε : ℝ},
  (∀ (x : RhoFloor.Track74.Cube n),
      (RhoFloor.Track88.wave (RhoFloor.Track88.wt x) - g x) ^ 2 +
          (RhoFloor.Track88.wave (RhoFloor.Track88.wt x + 1) - k x) ^ 2 ≤
        ε ^ 2) →
    (∀ a ∉ s, RhoFloor.Track74.hat g a = 0 ∧ RhoFloor.Track74.hat k a = 0) → (1 - ε ^ 2) * 2 ^ n ≤ ↑s.card
```

## [Static](../../../RhoFloor/Frontier/Track88Static.lean)

**2A.** A linear isomorphism out of the quotient gives the parity map.
Project back into the direction using a left inverse of its inclusion.
On each slice the resulting extended helper map is affine, so precomposing
the terminal gives a quadratic on the whole input space that agrees on
that slice. The product of parity equality bits selects the slice. For
adaptive helpers branch on the left factor and extend the affine route by
a constant times the right factor in each child.

```lean
@RhoFloor.Track88.parity_cut : ∀ {n k : ℕ} (U : Submodule RhoFloor.Track74.F (RhoFloor.Track74.Cube n)),
  Module.finrank RhoFloor.Track74.F ↥U + k = n → ∃ L, Function.Surjective ⇑L ∧ L.ker = U
@RhoFloor.Track88.slice_quadratic : ∀ {n m : ℕ} (H : RhoFloor.Track74.Cube n → RhoFloor.Track74.Cube m)
  (U : Submodule RhoFloor.Track74.F (RhoFloor.Track74.Cube n)),
  (∀ (x : RhoFloor.Track74.Cube n), RhoFloor.Track74.Aff fun u => H (x + ↑u)) →
    ∀ (q : RhoFloor.Track74.Cube n × RhoFloor.Track74.Cube m → RhoFloor.Track74.F),
      RhoFloor.Track74.Deg 2 q →
        ∀ (x : RhoFloor.Track74.Cube n),
          ∃ p, RhoFloor.Track74.Deg 2 p ∧ ∀ (y : RhoFloor.Track74.Cube n), y - x ∈ U → p y = q (y, H y)
@RhoFloor.Track88.static_degree : ∀ {n m k : ℕ} (H : RhoFloor.Track74.Cube n → RhoFloor.Track74.Cube m)
  (U : Submodule RhoFloor.Track74.F (RhoFloor.Track74.Cube n)),
  Module.finrank RhoFloor.Track74.F ↥U + k = n →
    (∀ (x : RhoFloor.Track74.Cube n), RhoFloor.Track74.Aff fun u => H (x + ↑u)) →
      ∀ (q : RhoFloor.Track74.Cube n × RhoFloor.Track74.Cube m → RhoFloor.Track74.F),
        RhoFloor.Track74.Deg 2 q → RhoFloor.Track74.Deg (k + 2) fun y => q (y, H y)
@RhoFloor.Track88.adaptive_helpers : ∀ {n k : ℕ} {V : Type} [inst : AddCommGroup V] {p : V → RhoFloor.Track74.F},
  RhoFloor.Track74.Helpers k p →
    ∀ (t : RhoFloor.Track74.Cube n → V), RhoFloor.Track74.Aff t → ∃ l, RhoFloor.Track88.Tree k (p ∘ t) l ∧ l ≤ 2 ^ k
```

## [Support](../../../RhoFloor/Frontier/Track88Support.lean)

**1B and 1C.** Choose a vertex minimizing closed-neighborhood size among
the remaining vertices. Removing it and its remaining neighbors loses at
most one in the sum of reciprocal sizes. Recurse and add this vertex
back to the independent set. Cauchy–Schwarz gives the cardinality bound
under the displayed sum-of-sizes premise. A negative term can be
complemented with a constant shift. Quotient and remainder recover a
radix digit. The final integer equality reconciles the split sizes.

```lean
@RhoFloor.Track88.greedy_support : ∀ {I : Type} [DecidableEq I] (N : I → Finset I),
  (∀ (i : I), i ∈ N i) →
    (∀ (i j : I), i ∈ N j → j ∈ N i) →
      ∀ (s : Finset I), ∃ T ⊆ s, (∀ i ∈ T, ∀ j ∈ T, j ∈ N i → j = i) ∧ ∑ i ∈ s, 1 / ↑(N i).card ≤ ↑T.card
@RhoFloor.Track88.independent_ratio : ∀ {I : Type} [DecidableEq I] (N : I → Finset I),
  (∀ (i : I), i ∈ N i) →
    (∀ (i j : I), i ∈ N j → j ∈ N i) →
      ∀ (s : Finset I),
        s.Nonempty →
          ∀ (C a : ℝ),
            ∑ i ∈ s, ↑(N i).card ≤ ↑s.card * (1 + C * a * (a - 1)) →
              ∃ T ⊆ s, (∀ i ∈ T, ∀ j ∈ T, j ∈ N i → j = i) ∧ ↑s.card / (1 + C * a * (a - 1)) ≤ ↑T.card
RhoFloor.Track88.negative_weight : ∀ (b w : ℤ), -w * b = w * (1 - b) - w
RhoFloor.Track88.radix_step : ∀ (a b w : ℕ), a < w → (a + w * b) % w = a ∧ (a + w * b) / w = b
RhoFloor.Track88.split_exponent : ∀ (n k b : ℕ), k ≤ n → n - k + 2 * b + (k + 1) / 2 = n - k / 2 + 2 * b
```

## [Tail](../../../RhoFloor/Frontier/Track88Tail.lean)

**1E.** Reduce the central binomial to factorials for exact arithmetic.
Use the square-root identity for the strict correction estimate. Charge
each omitted term at least 4^(t+1), expand (4h+1+h)^B and dominate by
the full nonnegative sum. A Taylor remainder bound at 56/81 proves the
logarithm inequality. Use 1+x ≤ exp x and the upper correction estimate.
For the lower tail, weight each term by exp(−j/16), sum the binomial and
bound exp(−1/16) by its quadratic upper approximation with a certified
remainder. Simplifying the exponent gives −pB/512.

```lean
RhoFloor.Track88.central75 : Nat.choose 74 37 = 1746130564335626209832 ∧ 48 * 2 ^ 148 < (75 * Nat.choose 74 37) ^ 2
RhoFloor.Track88.small_correction : RhoFloor.Track88.correction < RhoFloor.Track88.deleted / 4
RhoFloor.Track88.weighted_tail : ∀ (B t : ℕ) (h : ℝ),
  0 ≤ h →
    4 ^ (t + 1) * ∑ j ∈ Finset.range (B + 1) with t < j, ↑(B.choose j) * h ^ j * (1 + h) ^ (B - j) ≤ (1 + 5 * h) ^ B
RhoFloor.Track88.log_four : 112 / 81 < Real.log 4
RhoFloor.Track88.discard_error : ∀ (B t : ℕ),
  15 / 16 * RhoFloor.Track88.deleted * ↑B ≤ ↑t + 1 →
    ∑ j ∈ Finset.range (B + 1) with t < j,
        ↑(B.choose j) * RhoFloor.Track88.correction ^ j * (1 + RhoFloor.Track88.correction) ^ (B - j) ≤
      Real.exp (-RhoFloor.Track88.deleted * ↑B / 24)
RhoFloor.Track88.markov_masks : ∀ (B t : ℕ) (p : ℝ),
  0 ≤ p → p ≤ 1 → ↑t ≤ 15 / 16 * p * ↑B → RhoFloor.Track88.binLower B t p ≤ Real.exp (-p * ↑B / 512)
RhoFloor.Track88.saved_bits : ∀ (B : ℕ), RhoFloor.Track88.deleted * ↑B / 512 = 75 * ↑B / 2 ^ 84
```

## [Tensor](../../../RhoFloor/Frontier/Track88Tensor.lean)

**1E.** Identify a one-element mask with its unique element. Its character
is exactly the sign in the block cancellation. Exchange the retained-subset
sum and the input sum. For a fixed subset, factor the tensor transform
into independent block transforms. If there are too many singleton blocks,
some uncorrected factor vanishes. Count the candidate masks with the lower
tail bound, multiplying by all leftover masks. Reduction modulo three in
the cube-root polynomial proves the real root filter.

```lean
@RhoFloor.Track88.singleton_zero : ∀ {a : RhoFloor.Track88.Block},
  a ∈ RhoFloor.Track88.singletons →
    RhoFloor.Track88.blockSum (fun x => RhoFloor.Track88.phase x - RhoFloor.Track88.adjust x) a = 0
@RhoFloor.Track88.trimmed_transform : ∀ {B : ℕ} (t : ℕ) (a : Fin B → RhoFloor.Track88.Block)
  (H G : RhoFloor.Track88.Block → ℂ),
  ∑ x, RhoFloor.Track88.trimmed t (H ∘ x) (G ∘ x) * ∏ i, RhoFloor.Track88.charBlock (a i) (x i) =
    RhoFloor.Track88.trimmed t (RhoFloor.Track88.blockSum H ∘ a) (RhoFloor.Track88.blockSum G ∘ a)
@RhoFloor.Track88.truncated_support : ∀ {B : ℕ} (t : ℕ) (a : Fin B → RhoFloor.Track88.Block),
  t < {i | a i ∈ RhoFloor.Track88.singletons}.card →
    ∑ x,
        RhoFloor.Track88.trimmed t (RhoFloor.Track88.adjust ∘ x)
            ((fun y => RhoFloor.Track88.phase y - RhoFloor.Track88.adjust y) ∘ x) *
          ∏ i, RhoFloor.Track88.charBlock (a i) (x i) =
      0
RhoFloor.Track88.candidate_budget : ∀ (B t r : ℕ),
  ↑t ≤ 15 / 16 * RhoFloor.Track88.deleted * ↑B →
    2 ^ r * ↑{x | {i | x i ∈ RhoFloor.Track88.singletons}.card ≤ t}.card ≤
      2 ^ (75 * B + r) * Real.exp (-(75 * ↑B) / 2 ^ 84)
RhoFloor.Track88.root_filter : ∀ (j : ℕ), (1 + 2 * (RhoFloor.Track88.root3 ^ j).re) / 3 = if j % 3 = 0 then 1 else 0
```

## [Transfer](../../../RhoFloor/Frontier/Track88Transfer.lean)

**3A and 3B.** The copy counts retain all products before simplification.
Floor monotonicity gives the rate bound. Joint cut rank is bounded by the
dimension of the product of the two ranges. In the finite simulation,
a complete guess passes and soundness defeats every guess on a no input.
The last theorem is a conditional implication over abstract languages,
witness descriptions and machine predicates. Eventual completeness comes
from the assumed canonical tags under containment. Intersect its lengths
with those for PCP soundness and estimation. Apply the finite equivalence
and the supplied clock and compilation hypotheses to contradict the
assumed hierarchy. No complexity-class separation or solver runtime is
proved without these inputs.

```lean
RhoFloor.Track88.copy_budget : ∀ (s N : ℕ),
  (s + s, s - 1 + (s - 1)) = (2 * s, 2 * (s - 1)) ∧
    (s + s + s + 2, s + s + s + 1) = (3 * s + 2, 3 * s + 1) ∧ (s = 3 * N → 2 * s = 6 * N ∧ 3 * s + 2 = 9 * N + 2)
RhoFloor.Track88.copy_rate : ∀ (c : ℝ) (N : ℕ), 2 * ⌊c * ↑N⌋₊ ≤ ⌊2 * c * ↑N⌋₊ ∧ 3 * ⌊c * ↑N⌋₊ + 2 ≤ ⌊3 * c * ↑N⌋₊ + 2
@RhoFloor.Track88.joint_cut : ∀ {V A B : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track74.F V]
  [inst_2 : AddCommGroup A] [inst_3 : Module RhoFloor.Track74.F A] [inst_4 : AddCommGroup B]
  [inst_5 : Module RhoFloor.Track74.F B] [FiniteDimensional RhoFloor.Track74.F A]
  [FiniteDimensional RhoFloor.Track74.F B] (a : V →ₗ[RhoFloor.Track74.F] A) (b : V →ₗ[RhoFloor.Track74.F] B),
  (a.prod b).ker = a.ker ⊓ b.ker ∧
    Module.finrank RhoFloor.Track74.F ↥(a.prod b).range ≤
      Module.finrank RhoFloor.Track74.F ↥a.range + Module.finrank RhoFloor.Track74.F ↥b.range
@RhoFloor.Track88.simulation : ∀ {P R : Type} [inst : Fintype R] {L : ℕ},
  0 < L →
    ∀ (yes : Prop) (u v w z : P → Fin L → R → RhoFloor.Track74.F),
      (yes → ∃ p, (∀ (j : Fin L) (r : R), u p j r * v p j r * w p j r = 0) ∧ z p = fun j r => u p j r * v p j r) →
        ∀ (reject : P → R → RhoFloor.Track74.F),
          (∀ (p : P) (r : R), reject p r = 1 → ∃ j, u p j r * v p j r * w p j r = 1) →
            (¬yes → ∀ (p : P), 1 / 2 ≤ Finset.univ.expect fun r => RhoFloor.Track88.val (reject p r)) →
              ∀ (estimate : P → Fin L → ℝ),
                (∀ (p : P) (j : Fin L),
                    |estimate p j -
                          Finset.univ.expect fun r =>
                            RhoFloor.Track88.penalty (u p j r) (v p j r) (w p j r) (z p j r)| ≤
                      6 * (1 / (48 * ↑L))) →
                  (yes ↔ ∃ p, ∑ j, estimate p j < 1 / 4)
RhoFloor.Track88.williams_transfer : ∀ (H : ℕ → Prop) (Fast : (ℕ → Prop) → Prop),
  ¬Fast H →
    ∀ (N L : ℕ → ℕ) (Guess : ℕ → Type) (W : (n : ℕ) → RhoFloor.Track74.Cube n → RhoFloor.Track74.F)
      (eligible described : ((n : ℕ) → RhoFloor.Track74.Cube n → RhoFloor.Track74.F) → Prop),
      eligible W →
        ∀ (u v w z : (m : ℕ) → Guess m → Fin (L m) → RhoFloor.Track74.Cube (N m) → RhoFloor.Track74.F)
          (reject : (m : ℕ) → Guess m → RhoFloor.Track74.Cube (N m) → RhoFloor.Track74.F),
          (∀ᶠ (m : ℕ) in Filter.atTop,
              0 < L m ∧
                (∀ (p : Guess m) (r : RhoFloor.Track74.Cube (N m)),
                    reject m p r = 1 → ∃ j, u m p j r * v m p j r * w m p j r = 1) ∧
                  (¬H m → ∀ (p : Guess m), 1 / 2 ≤ Finset.univ.expect fun r => RhoFloor.Track88.val (reject m p r))) →
            (described W →
                ∀ᶠ (m : ℕ) in Filter.atTop,
                  H m →
                    ∃ p,
                      (∀ (j : Fin (L m)) (r : RhoFloor.Track74.Cube (N m)), u m p j r * v m p j r * w m p j r = 0) ∧
                        z m p = fun j r => u m p j r * v m p j r) →
              ∀ (estimate : (m : ℕ) → Guess m → Fin (L m) → ℝ),
                (∀ᶠ (m : ℕ) in Filter.atTop,
                    ∀ (p : Guess m) (j : Fin (L m)),
                      |estimate m p j -
                            Finset.univ.expect fun r =>
                              RhoFloor.Track88.penalty (u m p j r) (v m p j r) (w m p j r) (z m p j r)| ≤
                        6 * (1 / (48 * ↑(L m)))) →
                  ∀ (bill : ℕ → ℕ),
                    (∀ᶠ (m : ℕ) in Filter.atTop, bill m ≤ 2 ^ (m - Nat.clog 2 m)) →
                      (∀ (A : ℕ → Prop),
                          (∀ᶠ (m : ℕ) in Filter.atTop, bill m ≤ 2 ^ (m - Nat.clog 2 m)) →
                            (∀ᶠ (m : ℕ) in Filter.atTop, A m ↔ ∃ p, ∑ j, estimate m p j < 1 / 4) → Fast A) →
                        ¬∀ (f : (n : ℕ) → RhoFloor.Track74.Cube n → RhoFloor.Track74.F), eligible f → described f
```

## [Truncation](../../../RhoFloor/Frontier/Track88Truncation.lean)

**1E.** Expand the product by subsets and subtract the retained terms.
Bound the norm of every remaining term by the product of the block norms.
Group by cardinality to use the weighted tail bound. For support, a subset
of at most t corrections misses an element of any larger exceptional set.
The tensor identity is the finite product-of-sums formula. For counting,
fix the exact hit set, multiply independent singleton and nonsingleton
counts, then sum over all sets of size at most t. This gives the exact
binomial expression before applying Markov.

```lean
@RhoFloor.Track88.trim_error : ∀ {B : ℕ} (x : Fin B → RhoFloor.Track88.Block) (t : ℕ),
  15 / 16 * RhoFloor.Track88.deleted * ↑B ≤ ↑t + 1 →
    ‖∏ i, RhoFloor.Track88.phase (x i) -
          RhoFloor.Track88.trimmed t (fun i => RhoFloor.Track88.adjust (x i)) fun i =>
            RhoFloor.Track88.phase (x i) - RhoFloor.Track88.adjust (x i)‖ ≤
      Real.exp (-RhoFloor.Track88.deleted * ↑B / 24)
@RhoFloor.Track88.singleton_support : ∀ {B : ℕ} (H G : Fin B → ℂ) (t : ℕ) (A : Finset (Fin B)),
  t < A.card → (∀ i ∈ A, G i = 0) → RhoFloor.Track88.trimmed t H G = 0
@RhoFloor.Track88.tensor_sum : ∀ {B : ℕ} {X : Type} [inst : Fintype X] (f w : Fin B → X → ℂ),
  ∑ x, (∏ i, f i (x i)) * ∏ i, w i (x i) = ∏ i, ∑ y, f i y * w i y
RhoFloor.Track88.mask_count : ∀ (B t : ℕ) (A : Finset RhoFloor.Track88.Block),
  A.card = 75 →
    ↑{x | {i | x i ∈ A}.card ≤ t}.card = 2 ^ (75 * B) * RhoFloor.Track88.binLower B t RhoFloor.Track88.deleted
```

## [Width](../../../RhoFloor/Frontier/Track88Width.lean)

**2B and 2C.** Use the unique-witness equivalence of the Track 74 Tseitin
construction for the count. Compare the three rational rates directly and
factor the split charge. Scaling an enlarged-space estimate multiplies
absolute error by the transcript-space size. For a supplied separator,
distribute products over the two independent child sums. Aligned bags
obey the union cardinality bound. A small hitting set misses one row and
one column. Intervals meeting pairwise contain the maximum of their left
endpoints. The final theorem specializes Track 74's powering and Viola
recursion under its bias constraint.

```lean
@RhoFloor.Track88.tax_trace : ∀ {n h : ℕ} {p : RhoFloor.Track74.Cube n → RhoFloor.Track74.F},
  RhoFloor.Track74.Helpers h p →
    ∃ Q,
      (∀ (i : Fin (h + 1)), RhoFloor.Track74.Deg 2 (Q i)) ∧
        {z | ∀ (i : Fin (h + 1)), Q i z = 0}.card = RhoFloor.Track74.sat Finset.univ p
RhoFloor.Track88.tax_cutoffs : ∀ (r : ℚ),
  (8765 / 10000 * (1 + r) < 1 ↔ r < 247 / 1753) ∧
    (8040 / 10000 * (1 + r) < 1 ↔ r < 49 / 201) ∧ (6943 / 10000 * (1 + r) < 1 ↔ r < 3057 / 6943)
RhoFloor.Track88.split_tax : ∀ (a n h k : ℚ),
  1 / 2 ≤ a → n ≤ h → k ≤ n → k + a * (n + h - 2 * k) = a * (n + h) + (1 - 2 * a) * k ∧ n ≤ k + a * (n + h - 2 * k)
RhoFloor.Track88.scale_error : ∀ (p e : ℝ) (h : ℕ), |2 ^ h * e - p| = 2 ^ h * |e - p / 2 ^ h|
@RhoFloor.Track88.join_bags : ∀ {I A B : Type} [inst : Fintype I] [inst_1 : Fintype A] [inst_2 : Fintype B] (w : I → ℕ)
  (L : I → A → ℕ) (R : I → B → ℕ), ∑ i, (w i * ∑ a, L i a) * ∑ b, R i b = ∑ i, ∑ a, ∑ b, w i * L i a * R i b
@RhoFloor.Track88.aligned_size : ∀ {I : Type} [inst : DecidableEq I] (A B C : Finset I),
  (A ∪ B ∪ C).card ≤ A.card + B.card + C.card
@RhoFloor.Track88.grid_hitting : ∀ {l : ℕ} (s : Finset (Fin l × Fin l)),
  (∀ (i j : Fin l), ∃ p ∈ s, p.1 = i ∨ p.2 = j) → l ≤ s.card
@RhoFloor.Track88.path_helly : ∀ {I : Type} [Fintype I] [Nonempty I] (lo hi : I → ℕ),
  (∀ (i j : I), lo i ≤ hi j) → ∃ k, ∀ (i : I), lo i ≤ k ∧ k ≤ hi i
@RhoFloor.Track88.fixed_depth : ∀ {n : ℕ} (d k : ℕ),
  0 < k →
    ↑n / 2 ^ k ≤ 1 →
      ∃ X,
        RhoFloor.Track74.Fools (RhoFloor.Track74.copies X (2 ^ d)) (2 ^ d)
          (4 * RhoFloor.Track74.rootError (↑n / 2 ^ k) (2 ^ d - 1))
```
