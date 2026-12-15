# Track 83 · Rational avoidance and the limits of separate decoding

Import `RhoFloor.Frontier.Track83`. Its sole public source theorem is
`RhoFloor.Track83.track83_master_capstone`, a conjunction of all 117 public
component statements. The appendix prints each component in proof order.
See [the derivation](PROOF_DRAFT.md) and [checks and counts](TRACK83_LEAN_STATUS.md).

## Avoidance

Let $m,N$ be the numbers of inputs and outputs, $m\ge0$, and $d=m+1$.
Each entry is a sufficient **lower bound on $N$** for `Track73.Avoid G`.
A dash means that the table makes no claim for that case.

| Output family | Arbitrary order | Greedy, one block | Greedy, three blocks |
|---|---:|---:|---:|
| `Family 3`, including the `0x03fc` orbit | $19d$ | $12d$ | $9d$ |
| `Family 4`, including the `0x01fe` orbit | $33d$ | $20d$ | $16d$ |
| `Family 5` | $54d$ | — | — |
| `Track66.NC03`, all 256 three-input truth tables | $22m+18$ | $15m+11$ | $12m+8$ |
| `Mixed 4`, shapes 3 and 4 plus UAC | $34m+33$ | $21m+20$ | $17m+16$ |
| `Mixed 3`, shape 3 plus UAC | — | — | $10m+9$ |

`ShapeAt k` means a signed pin XOR a conjunction of exactly $k-1$ signed
literals, with arbitrary repetitions. The factorization requires $k\ge2$.
`Mixed` allows independent choices at every coordinate. The wire model for
`NC03` requires a map from `Fin 3` to `Fin m` for every output, so at $m=0$
and positive $N$ that hypothesis is empty. Track 60's $3m$ result is applied
only for $m\ge1$. `atlas_masks` accepts NPN variants of the two named shapes
and both parity tables `0x3cc3` and `0x6996` with arbitrary four-wire maps.

The ratios against $486d$ and $1350d$ are $54$ and $84.375$. The leading
coefficient ratios for all three-input gates and for `Mixed 4` are $803/12$
and $1351/17$. The two three-block bounds improve on the blueprint's MSS
benchmarks of $15d$ and $20d$. These are numerical comparisons only.

`signed_avoid` and `run_unique` give a unique rational signing trace for
fixed matrices, priority rule and initial state under the stated pricing and
margin conditions. A supplied order needs no search for a gate. Greedy
signing minimizes leverage, then compares traces weighted by the remaining
matrices after removal. This allows a stronger payment and a short rational
bin proof. Python separately checks the original budget grids. Lean proves
existence, correctness and uniqueness of the trace. No bit complexity or
executable implementation is asserted.

## Encodings and distinguishers

* `ik02` is an injection onto the determinant fiber in rotated block
  coordinates over $\mathbb F_2$. For the indicated formal entry census and
  tree split, $k\ge2$, the mask count is $4\binom{k}{3}+6\binom{k}{2}+k-2$
  with one more output. The symbolic monomial expansion is checked in
  Python for $2\le k\le16$. Lean proves the entry expansions, product position counts,
  indexed sums, mask counts and individual split fibers.
* `stretch_gap` assumes $0<s<L$, $R>0$, at least $R$ masks per bit and
  the exact totals. Then $N<(1+1/R)m$. The ratio tends to one if the
  minimum mask count tends to infinity. With $s=0$ equality can occur.
  `uv_fiber`, `uv_local` and `uv_stretch` cover dot products of length
  $r\ge2$, with $2r-3$ masks per entry. For square dimension $4r$,
  $m^2\le2(N-m)^3$ and $(N-m)^3\le4m^2$.
* For any seed length $s\ge0$ and vector length $M\ge0$, Goldreich splitting
  has $(m,N)=(s+M,2M)$ or $(s+2M,3M)$. Each half is onto for **each fixed
  input**. With $s/M\to0$ the respective ratios tend to $2$ and $3/2$.
  The Lean statements give exact finite identities and avoidance decoding.
  They make no computational security claim.
* Bias means absolute normalized parity expectation. Signed three-wire
  conjunctions on three distinct tail coordinates give a two-output bias
  at least $1/2$ when $N>m$. Signed two-wire conjunctions on two distinct
  tail coordinates give two-output bias at least $1/4$ or four-output
  bias exactly $1$ when $N>3m$. The pin may overlap the tail. The uniform
  three-gate gadget proves sharpness of the **shared-pin argument**.
  Uniformity on all $N$ outputs is impossible for any map when $N>m$.
* `repeated_mixture` at $N>m$ allows repeated signed literals in nonempty
  tails, provided one assignment satisfies all satisfiable tails reducing
  to two distinct wires. This covers unsigned two-wire tails with arbitrary
  repeats and signed three-wire tails on distinct coordinates.
  `repeated_pair_fails` exhibits a five-output, four-input violation of the
  proposed unrestricted Forest+Tag witness. While nonuniformity at $N>m$
  always implies a nonzero Walsh coefficient by Fourier inversion, whether a
  **uniform lower bound of $1/4$** holds for some nonempty subset in the
  unrestricted repeated-wire class is left open.
* The finite obstruction checks include the exact triangle and square
  images, alternating cancellation, merge and monotonicity criteria and
  the positive-rank floor under strict domination.

## Printed component types

The following is the complete output of Lean's `#check @…` commands with
`pp.fullNames` enabled. The capstone uses `type_of%` on the same constants.

```lean
RhoFloor.Track83.masks : ∀ (x : RhoFloor.Track73.Atlas.Four),
  RhoFloor.Track73.Atlas.table 1020 x = (x 3 ^^ Bool.true ^^ !x 1 && !x 2) ∧
    RhoFloor.Track73.Atlas.table 510 x = (x 3 ^^ Bool.true ^^ !x 0 && !x 1 && !x 2) ∧
      RhoFloor.Track73.Atlas.table 15555 x = (x 1 ^^ x 2 ^^ x 3 ^^ Bool.true) ∧
        RhoFloor.Track73.Atlas.table 27030 x = (x 0 ^^ x 1 ^^ x 2 ^^ x 3)
@RhoFloor.Track83.atlas_three : ∀ {ι : Type} {f : RhoFloor.Track73.Atlas.Four → Bool},
  RhoFloor.Track73.Atlas.NPN (RhoFloor.Track73.Atlas.table 1020) f →
    ∀ (w : Fin 4 → ι), RhoFloor.Track83.ShapeAt 3 fun x => f (x ∘ w)
@RhoFloor.Track83.atlas_four : ∀ {ι : Type} {f : RhoFloor.Track73.Atlas.Four → Bool},
  RhoFloor.Track73.Atlas.NPN (RhoFloor.Track73.Atlas.table 510) f →
    ∀ (w : Fin 4 → ι), RhoFloor.Track83.ShapeAt 4 fun x => f (x ∘ w)
@RhoFloor.Track83.atlas_union : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (f : J → RhoFloor.Track73.Atlas.Four → Bool) (w : J → Fin 4 → ι),
  (∀ (j : J),
      RhoFloor.Track73.UAC (f j) ∨
        RhoFloor.Track73.Atlas.NPN (RhoFloor.Track73.Atlas.table 1020) (f j) ∨
          RhoFloor.Track73.Atlas.NPN (RhoFloor.Track73.Atlas.table 510) (f j)) →
    17 * Fintype.card ι + 16 ≤ Fintype.card J → RhoFloor.Track73.Avoid fun x j => f j (x ∘ w j)
RhoFloor.Track83.parity_uac : RhoFloor.Track73.UAC (RhoFloor.Track73.Atlas.table 15555) ∧
  RhoFloor.Track73.UAC (RhoFloor.Track73.Atlas.table 27030)
@RhoFloor.Track83.atlas_masks : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (f : J → RhoFloor.Track73.Atlas.Four → Bool) (w : J → Fin 4 → ι),
  (∀ (i : J), ∃ t ∈ [1020, 510, 15555, 27030], RhoFloor.Track73.Atlas.NPN (RhoFloor.Track73.Atlas.table t) (f i)) →
    17 * Fintype.card ι + 16 ≤ Fintype.card J → RhoFloor.Track73.Avoid fun x j => f j (x ∘ w j)
@RhoFloor.Track83.fits_shape : ∀ {ι : Type} [inst : Fintype ι] {u : ℚ} {F : ℚ → ℚ} {k : ℕ},
  2 ≤ k →
    ∀ {f : RhoFloor.Track73.Cube ι → Bool},
      RhoFloor.Track83.ShapeAt k f →
        ∀ {a : ℚ},
          0 < a →
            0 < u →
              (∀ (c : ℚ), 0 ≤ c → c < 1 → RhoFloor.Track83.envelope a (2 * ↑k - 3) u c ≤ F c) →
                RhoFloor.Track83.Fits u F f
@RhoFloor.Track83.signed_avoid : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J] {u p : ℚ} {F : ℚ → ℚ}
  {g : ℕ → ℚ} {greedy : Bool} [inst_2 : DecidableEq ι] [inst_3 : DecidableEq J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J) (B E : J → RhoFloor.Track73.Mat (Option ι)),
  (∀ (i : J), RhoFloor.Track73.Major (B i) (E i)) →
    (∀ (i : J) (x : ι → Bool) (c : ℚ),
        0 ≤ c →
          c < 1 →
            have z := RhoFloor.Track73.liftSign x;
            (u + c) * z ⬝ᵥ Matrix.mulVec (B i) z - RhoFloor.Track73.sign (G x i) * z ⬝ᵥ Matrix.mulVec (E i) z ≤ F c) →
      ∀ (pick : (L : Finset J) → L.Nonempty → J),
        (∀ (L : Finset J) (h : L.Nonempty), pick L h ∈ L) →
          0 < u →
            RhoFloor.Track83.Pricing greedy u p (Fintype.card ι + 1) F g →
              g (Fintype.card J) + p * ((↑(Fintype.card ι) + 1) / u) < 0 →
                have d := Fintype.card (Option ι);
                have e := -(g (Fintype.card J) + p * (↑d / u)) / (↑d * u);
                ∃ y q,
                  RhoFloor.Track83.Run B E greedy pick Finset.univ (u • (e • 1 + ∑ i, B i)) y q ∧
                    ∀ (x : RhoFloor.Track73.Cube ι), G x ≠ y
@RhoFloor.Track83.priced_avoid : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J] {u p : ℚ} {F : ℚ → ℚ}
  {g : ℕ → ℚ} {greedy : Bool} (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  (∀ (i : J), RhoFloor.Track83.Fits u F fun x => G x i) →
    0 < u →
      RhoFloor.Track83.Pricing greedy u p (Fintype.card ι + 1) F g →
        g (Fintype.card J) + p * ((↑(Fintype.card ι) + 1) / u) < 0 → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.apply_plan : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J] {u p : ℚ} {F : ℚ → ℚ}
  {greedy : Bool} {C : ℕ},
  RhoFloor.Track83.Plan greedy C u p F →
    ∀ (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
      (∀ (i : J), RhoFloor.Track83.Fits u F fun x => G x i) →
        C * (Fintype.card ι + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
RhoFloor.Track83.greedy12 : RhoFloor.Track83.Plan Bool.true 12 (1 / 3) 2 (RhoFloor.Track83.envelope 2 3 (1 / 3))
RhoFloor.Track83.greedy20 : RhoFloor.Track83.Plan Bool.true 20 (13 / 50) (5 / 2)
  (RhoFloor.Track83.envelope (14 / 5) 5 (13 / 50))
RhoFloor.Track83.greedy9 : RhoFloor.Track83.Plan Bool.true 9 (9 / 25) (7 / 5)
  (RhoFloor.Track83.envelope (9 / 5) 3 (9 / 25))
RhoFloor.Track83.greedy16 : RhoFloor.Track83.Plan Bool.true 16 (27 / 100) (17 / 10)
  (RhoFloor.Track83.envelope (11 / 4) 5 (27 / 100))
@RhoFloor.Track83.single_block : ∀ {C : ℕ} {p u b₀ : ℚ} {F : ℚ → ℚ},
  0 < u →
    0 ≤ p →
      (∀ (q : ℚ), 0 ≤ q → F (RhoFloor.Track83.tilt q) ≤ b₀ + p * q) →
        ↑C * b₀ + p / u < 0 → RhoFloor.Track83.Plan Bool.true C u p F
@RhoFloor.Track83.three_blocks : ∀ {s r C : ℕ} {p u b₀ b₁ b₂ : ℚ} {F : ℚ → ℚ},
  s ≤ r →
    r ≤ C →
      0 < u →
        0 ≤ p →
          (∀ (q : ℚ), 0 ≤ q → F (RhoFloor.Track83.tilt q) ≤ b₀ + p * q) →
            (∀ (q : ℚ), 0 ≤ q → ↑s * q ≤ 1 / u → F (RhoFloor.Track83.tilt q) ≤ b₁ + p * q) →
              (∀ (q : ℚ), 0 ≤ q → ↑r * q ≤ 1 / u → F (RhoFloor.Track83.tilt q) ≤ b₂ + p * q) →
                ↑s * b₀ + (↑r - ↑s) * b₁ + (↑C - ↑r) * b₂ + p / u < 0 → RhoFloor.Track83.Plan Bool.true C u p F
@RhoFloor.Track83.top_fiber : ∀ {n : ℕ} (a b : RhoFloor.Track73.F) (t : RhoFloor.Track73.Bits n)
  (y : RhoFloor.Track73.F × RhoFloor.Track73.Bits n × RhoFloor.Track73.Bits n),
  (∃! m, RhoFloor.Track83.topCode a b t m = y) ↔ RhoFloor.Track83.parity (y, 0) = a + ∑ i, t i + b
RhoFloor.Track83.entry_masks : ∀ (n : ℕ),
  Fintype.card (RhoFloor.Track83.PathMask n) = 2 ^ RhoFloor.Track83.splits (n + 1) 2 ∧
    Fintype.card (RhoFloor.Track73.Bits n × RhoFloor.Track73.Bits n) = 2 ^ RhoFloor.Track83.splits (n + 1) 1 ∧
      Fintype.card (RhoFloor.Track83.PathOut n) = 2 ^ (RhoFloor.Track83.splits (n + 1) 2 + 1) ∧
        Fintype.card (RhoFloor.Track73.F × RhoFloor.Track73.Bits n × RhoFloor.Track73.Bits n) =
          2 ^ (RhoFloor.Track83.splits (n + 1) 1 + 1)
@RhoFloor.Track83.stretch_gap : ∀ {s L R m N : ℕ} (r : Fin L → ℕ),
  0 < s → s < L → 0 < R → (∀ (i : Fin L), R ≤ r i) → m = s + ∑ i, r i → N = ∑ i, (r i + 1) → ↑N < (1 + 1 / ↑R) * ↑m
@RhoFloor.Track83.slot_count : ∀ {n : ℕ} (i : Unit ⊕ Fin n),
  ∀ j ≤ n, (RhoFloor.Track83.slots i j).card = j - RhoFloor.Track83.rowNo i
@RhoFloor.Track83.last_slot_count : ∀ {n : ℕ} (i : Unit ⊕ Fin n),
  3 * (RhoFloor.Track83.slots i n).card = 3 * (n - RhoFloor.Track83.rowNo i) ∧
    ∑ j ∈ RhoFloor.Track83.slots i n, (RhoFloor.Track83.slots i ↑j).card = (n - RhoFloor.Track83.rowNo i).choose 2
@RhoFloor.Track83.regular_entry : ∀ {n : ℕ} (t r : RhoFloor.Track83.RBits n) (a : Matrix Unit Unit RhoFloor.Track73.F)
  (i : Unit ⊕ Fin n) (j : Fin n),
  RhoFloor.Track83.rowNo i ≤ ↑j →
    RhoFloor.Track83.randomized (RhoFloor.Track83.board t a) r i (Sum.inr j) =
      RhoFloor.Track83.board t a i (Sum.inr j) + RhoFloor.Track83.leftMask r i (Sum.inr j) +
        RhoFloor.Track83.products t r i j
@RhoFloor.Track83.last_entry : ∀ {n : ℕ} (t r : RhoFloor.Track83.RBits n) (a : Matrix Unit Unit RhoFloor.Track73.F)
  (i : Unit ⊕ Fin n),
  RhoFloor.Track83.randomized (RhoFloor.Track83.board t a) r i (Sum.inl ()) =
    RhoFloor.Track83.board t a i (Sum.inl ()) + RhoFloor.Track83.subdiagTerm r i +
      ∑ j ∈ RhoFloor.Track83.slots i n,
        (RhoFloor.Track83.leftMask r i (Sum.inr j) * t.2.2 j () +
              RhoFloor.Track83.board t a i (Sum.inr j) * r.2.2 j () +
            RhoFloor.Track83.leftMask r i (Sum.inr j) * r.2.2 j () +
          RhoFloor.Track83.products t r i j * r.2.2 j ())
@RhoFloor.Track83.end_bound : ∀ {a T t p r : ℚ},
  0 < a →
    0 ≤ p →
      1 ≤ t →
        t ≤ T →
          p * RhoFloor.Track83.shell a 1 - r ≤ 0 →
            p * RhoFloor.Track83.shell a T - r * T ≤ 0 → p * RhoFloor.Track83.shell a t - r * t ≤ 0
@RhoFloor.Track83.optimal_margin : ∀ {a T t : ℚ},
  0 < a →
    1 ≤ t →
      t ≤ T →
        have ρ := Max.max (RhoFloor.Track83.shell a 1) (RhoFloor.Track83.shell a T / T);
        RhoFloor.Track83.shell a t ≤ ρ * t ∧ (T + 1) ^ 2 ≤ 4 * T * ρ ^ 2 ∧ (a ^ 2 = T → (T + 1) ^ 2 = 4 * T * ρ ^ 2)
@RhoFloor.Track83.endpoint_cost : ∀ {a T t u c : ℚ},
  0 < a → 0 ≤ u + c → 1 ≤ t → t ≤ T → (u + c) * RhoFloor.Track83.shell a t - t ≤ RhoFloor.Track83.envelope a T u c
@RhoFloor.Track83.rank_two : ∀ {ι : Type} [inst : Fintype ι] {a : ℚ},
  0 < a →
    ∀ (u v : RhoFloor.Track73.Vec ι),
      RhoFloor.Track73.Major (RhoFloor.Track83.pairB a u v) (RhoFloor.Track83.pairE u v) ∧
        ∀ (x : RhoFloor.Track73.Vec ι),
          x ⬝ᵥ (RhoFloor.Track83.pairE u v).mulVec x = u ⬝ᵥ x * v ⬝ᵥ x ∧
            x ⬝ᵥ (RhoFloor.Track83.pairB a u v).mulVec x = a / 2 * (u ⬝ᵥ x) ^ 2 + (v ⬝ᵥ x) ^ 2 / (2 * a)
@RhoFloor.Track83.factor : ∀ {ι : Type} [inst : Fintype ι] {g : RhoFloor.Track73.Cube ι → Bool} {k : ℕ},
  2 ≤ k →
    RhoFloor.Track83.ShapeAt k g →
      ∀ {a : ℚ},
        0 < a →
          ∃ u v,
            RhoFloor.Track73.Major (RhoFloor.Track83.pairB a u v) (RhoFloor.Track83.pairE u v) ∧
              ∀ (x : ι → Bool),
                have z := RhoFloor.Track73.liftSign x;
                have t := RhoFloor.Track73.sign (g x) * z ⬝ᵥ (RhoFloor.Track83.pairE u v).mulVec z;
                1 ≤ t ∧ t ≤ 2 * ↑k - 3 ∧ z ⬝ᵥ (RhoFloor.Track83.pairB a u v).mulVec z = RhoFloor.Track83.shell a t
@RhoFloor.Track83.pure_plan : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J] {greedy : Bool} {C k : ℕ}
  {a u p : ℚ} (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Family k G →
    2 ≤ k →
      0 < a →
        RhoFloor.Track83.Plan greedy C u p (RhoFloor.Track83.envelope a (2 * ↑k - 3) u) →
          C * (Fintype.card ι + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.mixture_plan : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J] {greedy : Bool} {C k : ℕ}
  {a u p : ℚ} (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Mixed k G →
    2 ≤ k →
      0 < a →
        RhoFloor.Track83.Plan greedy C u p (RhoFloor.Track83.envelope a (2 * ↑k - 3) u) →
          ∀ {a₃ : ℚ},
            0 < a₃ →
              (∀ (c : ℚ),
                  0 ≤ c → c < 1 → RhoFloor.Track83.envelope a₃ 3 u c ≤ RhoFloor.Track83.envelope a (2 * ↑k - 3) u c) →
                Fintype.card ι + C * (Fintype.card ι + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.pure19 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Family 3 G → 19 * (Fintype.card ι + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.pure33 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Family 4 G → 33 * (Fintype.card ι + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.pure54 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Family 5 G → 54 * (Fintype.card ι + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.pure12 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Family 3 G → 12 * (Fintype.card ι + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.pure20 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Family 4 G → 20 * (Fintype.card ι + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.pure9 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Family 3 G → 9 * (Fintype.card ι + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.pure16 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Family 4 G → 16 * (Fintype.card ι + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.mixed34 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Mixed 4 G → 34 * Fintype.card ι + 33 ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.mixed21 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Mixed 4 G → 21 * Fintype.card ι + 20 ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.mixed17 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Mixed 4 G → 17 * Fintype.card ι + 16 ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.mixed10 : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J),
  RhoFloor.Track83.Mixed 3 G → 10 * Fintype.card ι + 9 ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.finite_karamata : ∀ {a : ℚ} {caps xs : List ℚ},
  0 < a →
    ∀ (T u : ℚ),
      List.Pairwise (fun x1 x2 => x1 ≥ x2) caps →
        (∀ X ∈ caps, X < 1) →
          List.Forall₂ (fun y Y => 0 ≤ y ∧ y ≤ Y) xs caps →
            (List.map (RhoFloor.Track83.loss a T u) xs).sum ≤
              (List.map (RhoFloor.Track83.loss a T u) (RhoFloor.Track83.frontFill caps xs.sum)).sum
@RhoFloor.Track83.forest_collision : ∀ {ι J : Type} (A : Finset J) (V : Finset ι) (p : J → ι) (e : J → Option ι),
  (∀ i ∈ A, p i ∈ V) →
    (∀ i ∈ A, ∀ (v : ι), e i = Option.some v → v ∈ V) →
      V.card < A.card →
        ∃ S ⊆ A,
          S.Nonempty ∧
            (∀ (x : RhoFloor.Track73.Cube ι), ∏ i ∈ S, RhoFloor.Track83.linearSpin (p i) (e i) x = 1) ∧
              ({i ∈ S | e i = Option.none} = ∅ ∨ ∃ i j, i ≠ j ∧ {i ∈ S | e i = Option.none} = {i, j})
@RhoFloor.Track83.one_mask : ∀ {n : ℕ} (a b c d e : RhoFloor.Track73.Bits n),
  (∀ (y : RhoFloor.Track73.Bits n × RhoFloor.Track73.Bits n),
      (∃! r, RhoFloor.Track83.encOne a b c d e r = y) ↔ RhoFloor.Track83.decOne y = RhoFloor.Track83.pFive a b c d e) ∧
    (Function.Surjective fun r => (RhoFloor.Track83.encOne a b c d e r).1) ∧
      Function.Surjective fun r => (RhoFloor.Track83.encOne a b c d e r).2
@RhoFloor.Track83.two_masks : ∀ {n : ℕ} (a b c d e : RhoFloor.Track73.Bits n),
  (∀ (y : RhoFloor.Track73.Bits n × RhoFloor.Track73.Bits n × RhoFloor.Track73.Bits n),
      (∃! m, RhoFloor.Track83.encTwo a b c d e m = y) ↔ RhoFloor.Track83.decTwo y = RhoFloor.Track83.pFive a b c d e) ∧
    (Function.Surjective fun m => (RhoFloor.Track83.encTwo a b c d e m).1) ∧
      Function.Surjective fun m => (RhoFloor.Track83.encTwo a b c d e m).2
@RhoFloor.Track83.p5_reduction : ∀ {n : ℕ} {X : Type} (a b c d e : X → RhoFloor.Track73.Bits n),
  have G := fun x => RhoFloor.Track83.pFive (a x) (b x) (c x) (d x) (e x);
  (∀ (y : RhoFloor.Track73.Bits n × RhoFloor.Track73.Bits n),
      (∀ (x : X) (r : RhoFloor.Track73.Bits n), RhoFloor.Track83.encOne (a x) (b x) (c x) (d x) (e x) r ≠ y) →
        ∀ (x : X), G x ≠ RhoFloor.Track83.decOne y) ∧
    ∀ (y : RhoFloor.Track73.Bits n × RhoFloor.Track73.Bits n × RhoFloor.Track73.Bits n),
      (∀ (x : X) (m : RhoFloor.Track73.Bits n × RhoFloor.Track73.Bits n),
          RhoFloor.Track83.encTwo (a x) (b x) (c x) (d x) (e x) m ≠ y) →
        ∀ (x : X), G x ≠ RhoFloor.Track83.decTwo y
RhoFloor.Track83.mask_counts : ∀ (s M : ℕ),
  Fintype.card (RhoFloor.Track73.Bits M) = 2 ^ M ∧
    Fintype.card (RhoFloor.Track73.Bits M × RhoFloor.Track73.Bits M) = 2 ^ (2 * M) ∧
      2 * (s + M) - 2 * M = 2 * s ∧ 3 * (s + 2 * M) - 2 * (3 * M) = 3 * s
@RhoFloor.Track83.upper_det : ∀ {n : ℕ} (U : RhoFloor.Track83.Tri n), (↑U).det = 1
@RhoFloor.Track83.upper_mul : ∀ {n : ℕ} (U V : RhoFloor.Track83.Tri n), RhoFloor.Track83.Upper (↑U * ↑V)
@RhoFloor.Track83.random_expansion : ∀ {n : ℕ} (t r : RhoFloor.Track83.RBits n)
  (a : Matrix Unit Unit RhoFloor.Track73.F),
  RhoFloor.Track83.randomized (RhoFloor.Track83.board t a) r =
    RhoFloor.Track83.board (RhoFloor.Track83.freePart t r) (a + r.2.1 * t.2.2 + (t.2.1 + r.2.1 * ↑t.1) * r.2.2)
@RhoFloor.Track83.free_bijective : ∀ {n : ℕ} (t : RhoFloor.Track83.RBits n),
  Function.Bijective (RhoFloor.Track83.freePart t)
@RhoFloor.Track83.ik02 : ∀ {n : ℕ} (t : RhoFloor.Track83.RBits n) (a : Matrix Unit Unit RhoFloor.Track73.F),
  Function.Injective (RhoFloor.Track83.randomized (RhoFloor.Track83.board t a)) ∧
    ∀ (M : RhoFloor.Track83.Border n),
      (∃ r, RhoFloor.Track83.randomized (RhoFloor.Track83.board t a) r = M) ↔
        (∃ s b, M = RhoFloor.Track83.board s b) ∧ Matrix.det M = Matrix.det (RhoFloor.Track83.board t a)
@RhoFloor.Track83.strict_loss : ∀ {x y z a : ℚ} (T u : ℚ),
  0 < a →
    x < y →
      y < z →
        z < 1 →
          (z - x) * RhoFloor.Track83.loss a T u y <
            (z - y) * RhoFloor.Track83.loss a T u x + (y - x) * RhoFloor.Track83.loss a T u z
@RhoFloor.Track83.karamata : ∀ {x y X Y a : ℚ} (T u : ℚ),
  0 < a →
    x < X →
      0 < y →
        0 ≤ x →
          y ≤ Y →
            Y ≤ X →
              X < 1 →
                have r := Min.min X (x + y);
                0 ≤ x + y - r ∧
                  x + y - r ≤ Y ∧
                    r ≤ X ∧
                      (r = X ∨ x + y - r = 0) ∧
                        RhoFloor.Track83.loss a T u x + RhoFloor.Track83.loss a T u y ≤
                          RhoFloor.Track83.loss a T u r + RhoFloor.Track83.loss a T u (x + y - r)
@RhoFloor.Track83.bin_chord : ∀ {a T u c h b w : ℚ},
  0 < a →
    0 ≤ c →
      c ≤ h →
        RhoFloor.Track83.envelope a T u 0 ≤ b →
          RhoFloor.Track83.envelope a T u h ≤ b + w * (h / (1 + h)) →
            RhoFloor.Track83.envelope a T u c ≤ b + w * (c / (1 + c))
@RhoFloor.Track83.price_bin : ∀ {a T u b p l h q : ℚ},
  0 < a →
    0 ≤ p →
      0 ≤ l →
        l ≤ q →
          RhoFloor.Track83.tilt q ≤ h →
            RhoFloor.Track83.envelope a T u 0 ≤ b →
              RhoFloor.Track83.envelope a T u h ≤ b + p * RhoFloor.Track83.rate l * (h / (1 + h)) →
                RhoFloor.Track83.envelope a T u (RhoFloor.Track83.tilt q) ≤ b + p * q
@RhoFloor.Track83.tilt_mono : ∀ {x y : ℚ}, 0 ≤ x → x ≤ y → RhoFloor.Track83.tilt x ≤ RhoFloor.Track83.tilt y
@RhoFloor.Track83.continuous_domination : ∀ {q P x u : ℚ} {n d : ℕ},
  0 < d → 0 ≤ q → (↑n + 1) * q ≤ P → P ≤ ↑d / u → ↑n / ↑d < x → x ≤ (↑n + 1) / ↑d → 0 < x ∧ x * q ≤ 1 / u
RhoFloor.Track83.gate_library : ∀ (a b c d : RhoFloor.Track73.F),
  RhoFloor.Track83.toBool (a * b + c) = RhoFloor.Track83.quadPin a b c ∧
    RhoFloor.Track83.toBool (a * b - c) = RhoFloor.Track83.quadPin a b c ∧
      RhoFloor.Track83.toBool (a * b * c + d) = RhoFloor.Track83.cubicPin a b c d ∧
        RhoFloor.Track83.toBool (a - b - c) = RhoFloor.Track83.xorThree a b c ∧
          RhoFloor.Track83.toBool (a - b + c) = RhoFloor.Track83.xorThree a b c ∧
            RhoFloor.Track83.toBool (a + b - c) = RhoFloor.Track83.xorThree a b c ∧
              RhoFloor.Track83.toBool (a + b + c - d) = RhoFloor.Track83.xorFour a b c d
@RhoFloor.Track83.uv_local : ∀ {n : ℕ} (U V : RhoFloor.Track73.Bits (n + 2)) (m : RhoFloor.Track83.PathMask n),
  have y := RhoFloor.Track83.uvCode U V m;
  have j := Fin.last (n + 1);
  RhoFloor.Track83.toBool y.1.1 = RhoFloor.Track83.quadPin (U 0) (V 0) (m.1 0) ∧
    RhoFloor.Track83.toBool y.2 = RhoFloor.Track83.quadPin (U j) (V j) (m.1 (Fin.last n)) ∧
      ∀ (i : Fin n),
        RhoFloor.Track83.toBool (y.1.2.1 i) = RhoFloor.Track83.quadPin (U i.castSucc.succ) (V i.castSucc.succ) (m.2 i) ∧
          RhoFloor.Track83.toBool (y.1.2.2 i) = RhoFloor.Track83.xorThree (m.1 i.succ) (m.1 i.castSucc) (m.2 i)
@RhoFloor.Track83.p5_local : ∀ {n : ℕ} (a b c d e r s : RhoFloor.Track73.Bits n),
  have y := RhoFloor.Track83.encOne a b c d e r;
  have z := RhoFloor.Track83.encTwo a b c d e (r, s);
  RhoFloor.Track83.decOne y = RhoFloor.Track83.pFive a b c d e ∧
    RhoFloor.Track83.decTwo z = RhoFloor.Track83.pFive a b c d e ∧
      ∀ (i : Fin n),
        RhoFloor.Track83.toBool (y.1 i) = RhoFloor.Track83.quadPin (d i) (e i) (r i) ∧
          RhoFloor.Track83.toBool (y.2 i) = RhoFloor.Track83.xorFour (a i) (b i) (c i) (r i) ∧
            RhoFloor.Track83.toBool (z.1 i) = RhoFloor.Track83.quadPin (d i) (e i) (r i) ∧
              RhoFloor.Track83.toBool (z.2.1 i) = RhoFloor.Track83.xorThree (a i) (r i) (s i) ∧
                RhoFloor.Track83.toBool (z.2.2 i) = RhoFloor.Track83.xorThree (b i) (c i) (s i)
RhoFloor.Track83.aik_outputs : ∀ (n : ℕ),
  0 < n →
    ∑ j ∈ Finset.range n, ∑ t ∈ Finset.range (j + 1), (RhoFloor.Track83.splits t 2 + 1) +
        ∑ t ∈ Finset.range (n + 1), (RhoFloor.Track83.splits (3 * t + t.choose 2) (if t = n then 1 else 2) + 1) =
      RhoFloor.Track83.aikBits (n + 1) + 1
RhoFloor.Track83.aik_sizes : RhoFloor.Track83.aikBits 2 = 6 ∧
  RhoFloor.Track83.aikBits 3 = 23 ∧ RhoFloor.Track83.aikBits 4 = 54 ∧ RhoFloor.Track83.aikBits 10 = 758
@RhoFloor.Track83.hard_shape : ∀ {m : ℕ} {g : RhoFloor.Track60.Dial m → RhoFloor.Track57.Bit},
  RhoFloor.Track66.Hard g → RhoFloor.Track83.ShapeAt 3 fun x => RhoFloor.Track83.toBool (g (RhoFloor.Track83.toBit ∘ x))
@RhoFloor.Track83.nc03_lift : ∀ {m N C : ℕ} (G : RhoFloor.Track60.Printer m N),
  RhoFloor.Track66.NC03 G →
    2 ≤ C →
      (∀ (H : RhoFloor.Track73.Cube (Fin m) → RhoFloor.Track73.Cube (Fin (C * (m + 1)))),
          RhoFloor.Track83.Family 3 H → RhoFloor.Track73.Avoid H) →
        (C + 3) * m + (C - 1) ≤ N → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.nc03_22 : ∀ {m N : ℕ} (G : RhoFloor.Track60.Printer m N),
  RhoFloor.Track66.NC03 G → 22 * m + 18 ≤ N → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.nc03_15 : ∀ {m N : ℕ} (G : RhoFloor.Track60.Printer m N),
  RhoFloor.Track66.NC03 G → 15 * m + 11 ≤ N → RhoFloor.Track73.Avoid G
@RhoFloor.Track83.nc03_12 : ∀ {m N : ℕ} (G : RhoFloor.Track60.Printer m N),
  RhoFloor.Track66.NC03 G → 12 * m + 8 ≤ N → RhoFloor.Track73.Avoid G
RhoFloor.Track83.gadget_uniform : ∀ (t : RhoFloor.Track83.Triple), {x | RhoFloor.Track83.gadget x = t}.card = 2
RhoFloor.Track83.triangle_surjective : Function.Surjective RhoFloor.Track83.triangle
RhoFloor.Track83.square_missing : ∀ (y : RhoFloor.Track83.Quad),
  (¬∃ p a b c d, RhoFloor.Track83.square p a b c d = y) ↔
    y = (Bool.true, Bool.false, Bool.true, Bool.false) ∨ y = (Bool.false, Bool.true, Bool.false, Bool.true)
RhoFloor.Track83.cancellation : ∀ (p a b c d : ℚ),
  -(p * (1 + a + b)) + p * (1 + b + c) - p * (1 + c + d) + p * (1 + d + a) = 0
RhoFloor.Track83.collapse_test : ∀ (s t y : Bool),
  (∀ (a b c d : Bool), a ≤ c → b ≤ d → RhoFloor.Track83.fixing a b y s t ≤ RhoFloor.Track83.fixing c d y s t) ↔
    s = y ∧ t = y
RhoFloor.Track83.merge_test : ∀ (y : Bool),
  (∀ (b : Bool), ∃ c, (Bool.true && b ^^ c) = y) ∧
    (∀ (c : Bool), ∃ b, (Bool.true && b ^^ c) = y) ∧
      (∀ (b c : Bool), (Bool.false && b ^^ c) = y → c = y) ∧
        ∀ (a b c : Bool), (a && b ^^ c) = y → c ≠ y → a = Bool.true ∧ b = Bool.true
RhoFloor.Track83.repeated_pair_fails : RhoFloor.Track83.bias RhoFloor.Track83.repetition {0, 1} = 0
@RhoFloor.Track83.repeated_mixture : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J] [inst_2 : DecidableEq ι]
  (p : J → ι) (b : J → Bool) (l : J → List (ι × Bool)) (v : RhoFloor.Track73.Cube ι),
  (∀ (i : J), l i ≠ []) →
    (∀ (i : J),
        (RhoFloor.Track83.wires (l i)).card = 2 →
          (∃ x, RhoFloor.Track83.term (l i) x = Bool.true) → RhoFloor.Track83.term (l i) v = Bool.true) →
      Fintype.card ι < Fintype.card J →
        ∃ S, S.Nonempty ∧ 1 / 4 ≤ RhoFloor.Track83.bias (fun x i => x (p i) ^^ b i ^^ RhoFloor.Track83.term (l i) x) S
@RhoFloor.Track83.signed_cubic : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J) (p : J → ι) (b : J → Bool)
  (f : J → RhoFloor.Track73.Cube ι → Bool),
  (∀ (i : J), RhoFloor.Track83.Cylinder 3 (f i)) →
    (∀ (i : J) (x : RhoFloor.Track73.Cube ι), G x i = (x (p i) ^^ b i ^^ f i x)) →
      Fintype.card ι < Fintype.card J → ∃ S, S.card = 2 ∧ 1 / 2 ≤ RhoFloor.Track83.bias G S
@RhoFloor.Track83.signed_quadratic : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J) (p : J → ι) (b : J → Bool)
  (f : J → RhoFloor.Track73.Cube ι → Bool),
  (∀ (i : J), RhoFloor.Track83.Cylinder 2 (f i)) →
    (∀ (i : J) (x : RhoFloor.Track73.Cube ι), G x i = (x (p i) ^^ b i ^^ f i x)) →
      3 * Fintype.card ι < Fintype.card J →
        (∃ S, S.card = 2 ∧ 1 / 4 ≤ RhoFloor.Track83.bias G S) ∨ ∃ S, S.card = 4 ∧ RhoFloor.Track83.bias G S = 1
RhoFloor.Track83.column_sum : ∀ (n : ℕ), ∑ j ∈ Finset.range n, j = n.choose 2
RhoFloor.Track83.triple_sum : ∀ (n : ℕ), ∑ j ∈ Finset.range n, j.choose 2 = n.choose 3
RhoFloor.Track83.matrix_randomness : ∀ (n : ℕ), Nat.card (RhoFloor.Track83.RBits n) = 2 ^ ((n + 1).choose 2 + n)
RhoFloor.Track83.tree_slots : ∀ (m l x : ℕ), 1 ≤ m + x → (2 * (m + x - 1) + l ≤ m + 3 * x ↔ m + l - 2 ≤ x)
RhoFloor.Track83.monomial_census : ∀ (n : ℕ),
  ∑ t ∈ Finset.range (n + 1), t.choose 2 = (n + 1).choose 3 ∧
    ∑ j ∈ Finset.range n, ∑ t ∈ Finset.range (j + 1), t + ∑ t ∈ Finset.range (n + 1), 3 * t =
      (n + 1).choose 3 + 3 * (n + 1).choose 2
RhoFloor.Track83.aik_count : ∀ (n : ℕ),
  0 < n →
    (n + 1).choose 2 + n + RhoFloor.Track83.regularMasks n + RhoFloor.Track83.lastMasks n =
      RhoFloor.Track83.aikBits (n + 1)
RhoFloor.Track83.aik_cubic : ∀ (k : ℕ), 2 ≤ k → 3 * RhoFloor.Track83.aikBits k + 2 * k + 6 = 2 * k ^ 3 + 3 * k ^ 2
@RhoFloor.Track83.rank_bounds : ∀ {ι : Type} [inst : Fintype ι] (a : ℚ) (u v : RhoFloor.Track73.Vec ι),
  (RhoFloor.Track83.pairB a u v).rank ≤ 2 ∧ (RhoFloor.Track83.pairE u v).rank ≤ 2
@RhoFloor.Track83.trace_budget : ∀ {N d : ℕ} {u : ℚ} (ψ q c : ℕ → ℚ),
  ψ 0 ≤ ↑d / u →
    0 ≤ ψ N →
      (∀ i < N, ψ (i + 1) + RhoFloor.Track83.charge (q i) (c i) ≤ ψ i) →
        ∑ i ∈ Finset.range N, q i / (1 + (1 + c i) * q i) ≤ ↑d / u
@RhoFloor.Track83.start_budget : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {D : RhoFloor.Track73.Mat ι},
  Matrix.PosSemidef D →
    ∀ {u e : ℚ},
      0 < u →
        0 < e →
          have S := u • (e • 1 + D);
          Matrix.PosDef S ∧ RhoFloor.Track73.phi D S ≤ ↑(Fintype.card ι) / u
@RhoFloor.Track83.positive_rank_floor : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J] (P : Matrix ι J ℚ)
  (Q : Matrix J ι ℚ) (D : RhoFloor.Track73.Mat ι),
  Matrix.PosSemidef D → (P * Q - D).PosDef → Fintype.card ι ≤ Fintype.card J
@RhoFloor.Track83.sos_sound : ∀ {a t u p r q : ℚ},
  0 ≤ q →
    0 ≤ RhoFloor.Track83.polyCert a t u p r q →
      (u + RhoFloor.Track83.tilt q) * RhoFloor.Track83.shell a t - t ≤ -r + p * RhoFloor.Track83.payment Bool.false q
RhoFloor.Track83.arbitrary3 : RhoFloor.Track83.Plan Bool.false 19 (7 / 25) (31 / 10)
  (RhoFloor.Track83.envelope (5 / 2) 3 (7 / 25))
RhoFloor.Track83.arbitrary4 : RhoFloor.Track83.Plan Bool.false 33 (1 / 5) (41 / 10)
  (RhoFloor.Track83.envelope (7 / 2) 5 (1 / 5))
RhoFloor.Track83.arbitrary5 : RhoFloor.Track83.Plan Bool.false 54 (4 / 25) (53 / 10)
  (RhoFloor.Track83.envelope (9 / 2) 7 (4 / 25))
@RhoFloor.Track83.tilt_identity : ∀ {q : ℚ},
  0 ≤ q →
    0 ≤ RhoFloor.Track83.tilt q ∧
      RhoFloor.Track83.tilt q < 1 ∧
        RhoFloor.Track83.tilt q / (1 - RhoFloor.Track83.tilt q ^ 2) - q = q ^ 4 / (1 + 2 * q + 2 * q ^ 2) ∧
          (1 - RhoFloor.Track83.tilt q ^ 2) * q ≤ RhoFloor.Track83.tilt q ∧ RhoFloor.Track83.tilt q ≤ q
@RhoFloor.Track83.shrink_step : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {S D B E : RhoFloor.Track73.Mat ι} (greedy : Bool),
  Matrix.PosDef S →
    Matrix.PosSemidef D →
      RhoFloor.Track73.Major B E →
        ∀ {q : ℚ},
          (S⁻¹ * B).trace = q →
            have c := RhoFloor.Track83.tilt q;
            have W := if greedy = Bool.true then D else D + B;
            have y :=
              Decidable.decide (RhoFloor.Track73.phi W (S + c • B + E) < RhoFloor.Track73.phi W (S + c • B - E));
            have R := S + c • B - RhoFloor.Track73.sign y • E;
            Matrix.PosDef R ∧
              RhoFloor.Track73.phi D R + RhoFloor.Track83.payment greedy q ≤ RhoFloor.Track73.phi (D + B) S ∧
                RhoFloor.Track83.charge q c ≤ RhoFloor.Track83.payment greedy q
@RhoFloor.Track83.shrinking_schedule : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {S : RhoFloor.Track73.Mat ι} {greedy : Bool} {u p : ℚ} {F : ℚ → ℚ} {g : ℕ → ℚ} (B E : J → RhoFloor.Track73.Mat ι),
  (∀ (i : J), RhoFloor.Track73.Major (B i) (E i)) →
    ∀ [inst_2 : DecidableEq J] (pick : (L : Finset J) → L.Nonempty → J),
      (∀ (L : Finset J) (h : L.Nonempty), pick L h ∈ L) →
        ∀ (A : Finset J),
          Matrix.PosDef S →
            RhoFloor.Track73.phi (∑ i ∈ A, B i) S ≤ ↑(Fintype.card ι) / u →
              RhoFloor.Track83.Pricing greedy u p (Fintype.card ι) F g →
                ∃ y q,
                  RhoFloor.Track83.Run B E greedy pick A S y q ∧
                    (∀ i ∈ A, 0 ≤ q i) ∧
                      Matrix.PosDef
                          (S + ∑ i ∈ A, (RhoFloor.Track83.tilt (q i) • B i - RhoFloor.Track73.sign (y i) • E i)) ∧
                        ∑ i ∈ A, RhoFloor.Track83.charge (q i) (RhoFloor.Track83.tilt (q i)) ≤
                            RhoFloor.Track73.phi (∑ i ∈ A, B i) S ∧
                          ∑ i ∈ A, RhoFloor.Track83.payment greedy (q i) ≤ RhoFloor.Track73.phi (∑ i ∈ A, B i) S ∧
                            ∑ i ∈ A, F (RhoFloor.Track83.tilt (q i)) ≤
                              g A.card + p * RhoFloor.Track73.phi (∑ i ∈ A, B i) S
@RhoFloor.Track83.run_unique : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {S : RhoFloor.Track73.Mat ι}
  {greedy : Bool} (B E : J → RhoFloor.Track73.Mat ι) [inst_2 : DecidableEq J] {pick : (L : Finset J) → L.Nonempty → J}
  {A : Finset J} {y z : J → Bool} {q r : J → ℚ},
  RhoFloor.Track83.Run B E greedy pick A S y q → RhoFloor.Track83.Run B E greedy pick A S z r → y = z ∧ q = r
@RhoFloor.Track83.path_decode : ∀ {n : ℕ} (a b : RhoFloor.Track73.F) (t : RhoFloor.Track73.Bits n)
  (m : RhoFloor.Track83.PathMask n), RhoFloor.Track83.parity (RhoFloor.Track83.pathCode a b t m) = a + ∑ i, t i + b
@RhoFloor.Track83.path_fiber : ∀ {n : ℕ} (a b : RhoFloor.Track73.F) (t : RhoFloor.Track73.Bits n)
  (y : RhoFloor.Track83.PathOut n),
  (∃! m, RhoFloor.Track83.pathCode a b t m = y) ↔ RhoFloor.Track83.parity y = a + ∑ i, t i + b
@RhoFloor.Track83.uv_fiber : ∀ {n : ℕ} (U V : RhoFloor.Track73.Bits (n + 2)) (y : RhoFloor.Track83.PathOut n),
  (∃! m, RhoFloor.Track83.uvCode U V m = y) ↔ RhoFloor.Track83.parity y = ∑ i, U i * V i
RhoFloor.Track83.path_size : ∀ (n : ℕ),
  Fintype.card (RhoFloor.Track83.PathMask n) = 2 ^ (2 * (n + 2) - 3) ∧
    Fintype.card (RhoFloor.Track83.PathOut n) = 2 ^ (2 * (n + 2) - 2)
RhoFloor.Track83.uv_stretch : ∀ (r : ℕ),
  2 ≤ r →
    have n := 4 * r;
    have m := 2 * n * r + n ^ 2 * (2 * r - 3);
    have N := n ^ 2 * (2 * r - 2);
    2 * m = n ^ 2 * (n - 5) ∧ 2 * N = 2 * m + n ^ 2 ∧ m ^ 2 ≤ 2 * (N - m) ^ 3 ∧ (N - m) ^ 3 ≤ 4 * m ^ 2
@RhoFloor.Track83.stretch_ceiling : ∀ {s L R : ℕ} (r : Fin L → ℕ),
  0 < s →
    s < L →
      0 < R →
        (∀ (i : Fin L), R ≤ r i) →
          have m := s + ∑ i, r i;
          have N := ∑ i, (r i + 1);
          N = m + (L - s) ∧ N * R < (R + 1) * m
@RhoFloor.Track83.support_bound : ∀ {R O : ℕ}
  (sim : RhoFloor.Track73.F × RhoFloor.Track73.Bits R → RhoFloor.Track73.Bits O), Function.Surjective sim → O ≤ R + 1
@RhoFloor.Track83.tag_bias : ∀ {ι : Type} [inst : Fintype ι] {v : RhoFloor.Track73.Cube ι}
  {f g : RhoFloor.Track73.Cube ι → Bool},
  RhoFloor.Track83.Tag v f →
    RhoFloor.Track83.Tag v g →
      1 / 4 * RhoFloor.Track83.mass ι ≤ ∑ x, RhoFloor.Track73.sign (f x) * RhoFloor.Track73.sign (g x)
@RhoFloor.Track83.forest_tag : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : Fintype J]
  (G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J) (v : RhoFloor.Track73.Cube ι),
  (∀ (i : J), RhoFloor.Track83.Tagged v fun x => G x i) →
    Fintype.card ι < Fintype.card J → ∃ S, S.Nonempty ∧ 1 / 4 ≤ RhoFloor.Track83.bias G S
@RhoFloor.Track83.literals : ∀ {ι : Type} [inst : DecidableEq ι] (l : List (ι × Bool)) {x : RhoFloor.Track73.Cube ι},
  RhoFloor.Track83.term l x = Bool.true →
    ∀ (y : RhoFloor.Track73.Cube ι), RhoFloor.Track83.term l y = Bool.true ↔ ∀ i ∈ RhoFloor.Track83.wires l, y i = x i
@RhoFloor.Track83.normalize : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (v : RhoFloor.Track73.Cube ι)
  (p : ι) (b : Bool) (l : List (ι × Bool)),
  l ≠ [] →
    ((RhoFloor.Track83.wires l).card = 2 →
        (∃ x, RhoFloor.Track83.term l x = Bool.true) → RhoFloor.Track83.term l v = Bool.true) →
      RhoFloor.Track83.Tagged v fun x => x p ^^ b ^^ RhoFloor.Track83.term l x
RhoFloor.Track83.mass_pos : ∀ (ι : Type) [inst : Fintype ι], 0 < RhoFloor.Track83.mass ι
@RhoFloor.Track83.cylinder_mass : ∀ {ι : Type} [inst : Fintype ι] {k : ℕ} {f : RhoFloor.Track73.Cube ι → Bool},
  RhoFloor.Track83.Cylinder k f → 2 ^ k * ↑(RhoFloor.Track83.weight f) = RhoFloor.Track83.mass ι
@RhoFloor.Track83.overlap : ∀ {ι : Type} [inst : Fintype ι] {f g : RhoFloor.Track73.Cube ι → Bool},
  RhoFloor.Track83.Cylinder 2 f →
    RhoFloor.Track83.Cylinder 2 g →
      ∀ {x : RhoFloor.Track73.Cube ι},
        f x = Bool.true →
          g x = Bool.true → RhoFloor.Track83.mass ι ≤ 16 * ↑(RhoFloor.Track83.weight fun y => f y && g y)
@RhoFloor.Track83.pair_expectation : ∀ {ι : Type} [inst : Fintype ι] (f g : RhoFloor.Track73.Cube ι → Bool),
  ∑ x, RhoFloor.Track73.sign (f x) * RhoFloor.Track73.sign (g x) =
    RhoFloor.Track83.mass ι - 2 * ↑(RhoFloor.Track83.weight f) - 2 * ↑(RhoFloor.Track83.weight g) +
      4 * ↑(RhoFloor.Track83.weight fun y => f y && g y)
@RhoFloor.Track83.bias_lower : ∀ {ι J : Type} [inst : Fintype ι] {G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J}
  {S : Finset J} {z r : ℚ} {f : RhoFloor.Track73.Cube ι → ℚ},
  |z| = 1 →
    (∀ (x : RhoFloor.Track73.Cube ι), ∏ i ∈ S, RhoFloor.Track73.sign (G x i) = z * f x) →
      r * RhoFloor.Track83.mass ι ≤ ∑ x, f x → r ≤ RhoFloor.Track83.bias G S
RhoFloor.Track83.abs_spin : ∀ (b : Bool), |RhoFloor.Track73.sign b| = 1
@RhoFloor.Track83.collision : ∀ {ι J : Type} [inst : Fintype ι] {G : RhoFloor.Track73.Cube ι → RhoFloor.Track73.Cube J}
  {i j : J} [inst_1 : DecidableEq J],
  i ≠ j →
    ∀ {f g : RhoFloor.Track73.Cube ι → Bool} {a b : Bool} {p : ι},
      (∀ (x : RhoFloor.Track73.Cube ι), G x i = (x p ^^ a ^^ f x)) →
        (∀ (x : RhoFloor.Track73.Cube ι), G x j = (x p ^^ b ^^ g x)) →
          ∀ {r : ℚ},
            r * RhoFloor.Track83.mass ι ≤
                RhoFloor.Track83.mass ι - 2 * ↑(RhoFloor.Track83.weight f) - 2 * ↑(RhoFloor.Track83.weight g) +
                  4 * ↑(RhoFloor.Track83.weight fun x => f x && g x) →
              r ≤ RhoFloor.Track83.bias G {i, j}
@RhoFloor.Track83.weighted_woodbury : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {S B E D : RhoFloor.Track73.Mat ι} {q c : ℚ},
  Matrix.PosDef S →
    Matrix.PosSemidef D →
      RhoFloor.Track73.Major B E →
        (S⁻¹ * B).trace = q →
          0 ≤ c →
            c < 1 →
              (1 - c ^ 2) * q ≤ c →
                Matrix.PosDef (S + c • B - E) ∧
                  Matrix.PosDef (S + c • B + E) ∧
                    RhoFloor.Track73.phi D (S + c • B - E) + RhoFloor.Track73.phi D (S + c • B + E) ≤
                      2 * RhoFloor.Track73.phi D S
@RhoFloor.Track83.charge_le : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {S B E : RhoFloor.Track73.Mat ι}
  {q c : ℚ},
  Matrix.PosDef S →
    RhoFloor.Track73.Major B E →
      (S⁻¹ * B).trace = q →
        0 ≤ c →
          ∀ {s : ℚ},
            s ^ 2 = 1 →
              Matrix.PosDef (S + c • B - s • E) →
                RhoFloor.Track83.charge q c ≤ RhoFloor.Track73.phi B (S + c • B - s • E)
```
