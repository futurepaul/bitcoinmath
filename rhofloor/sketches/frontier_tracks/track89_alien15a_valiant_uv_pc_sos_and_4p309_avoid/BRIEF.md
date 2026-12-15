# Track 89 · Binary products and signed avoidance

**The central degree statement is `pc_exact`.** For matrices over the two-element field, 1 ≤ r and rank Y > r, the least Boolean polynomial-calculus refutation degree of the eliminated product is r+2. The lower bound applies to a dynamic derivation, including degree drops after cancellation.

| Result | Kernel statements and scope |
|---|---|
| Rank-two wires | On the identity target, a rank-eleven degree-two Gram at n=3 and the degree-three loss −295/1024. The degree-two loss −7/576 at n=4 extends to all larger n by restriction. The pair table works at degree two. Lifted literal tests contradict degree-three SA for n ≥ 3. |
| Higher ranks | At r ≥ 3, independent seeds give the affine Gram. A symmetric cubic correction preserves product rows, enforces each parity lift and keeps all triple probabilities nonnegative. At r = 3, two opposite signs in the **same row** give a degree-four obstruction under the fixed hyperbola correlations. With the lifted parity identities of `RowPair` and all three E[aᵢbᵢ] = 1/2, `fixed_pairs` gives a square of expectation −9/4. The unrestricted degree-four question remains open. |
| Other wire bounds | Consistent frame averages on at most d rows and d columns for 2d ≤ r. For rank Y > r, the indicator proof gives the r²+3r+1 bound using the explicitly stated prefix tests. |
| Recovery | For n ≥ 2 the polar adjoint algebra, the center and an inner-inverse rank drop give the two sides and the mechanism for passing to a smaller corner. For `r < n`, a verified chart gives an avoided word of decoded rank n. A nonzero additive linear perturbation fails the diagonal test for the original orientation. |
| Row errors and P₅ | For `r < n`, the design with r+1 disjoint row supports of equal width w and all other rows zero has exact radius w. Taking the **maximal equal block width** w = ⌊n/(r+1)⌋ gives `floor_design`. For n > 1, rank one attains the universal ceiling ⌊n/2⌋. For rank r ≥ 1 the universal construction uses ⌊(n−r+1)/2⌋ errors in the range r ≤ n. Nonzero product functionals have polar rank at least 2r. A P₅ coordinate has rank at most two. |
| Signed gates | The rational signing proof uses 1000N ≥ 4309(m+1) on the signed projection. With K arbitrary additional outputs, the mixed bound is 1000(N+K) ≥ 1000m + 4309(m+1). The six-variable result covers 31 gates, including repeated slots. |
| Twin planes | The first missed Hamming weight is five over every finite field. The proof includes the cancellation and restoration of each shared pin. |
| Matched gates | Both normalized predicates on the specified 3 by 2 target have degree-three moment witnesses and a degree-four vector contradiction. The forced parity reduction uses degree three and passes degree two. The cyclic construction needs distinct adjacent selectors and a third selector in each participating group. |

### Interpretation

The wire proofs use local filtered rows and their Gram or literal tests. The coefficients are in the indicated real or rational field. Boolean PC uses ordinary multivariate polynomials before the truth-table transform. These are different degree conventions. The mixed count argument allows arbitrary additional outputs and makes an existence claim for that projection.

For `r < n` under the scramble promise, deterministic recovery selects the least verified chart word in the supplied enumeration. The executable verifier also carries out the center, Frobenius and flattening calculations. Lean proves the algebraic characterization, the corner and chart lemmas and deterministic finite selection. A polynomial running-time bound for a full recognition implementation and a time bound for graph traversal are outside the Lean statements. The cycle theorem takes the supplied cycle in order. The general wire upper bound takes the displayed local prefix multiples as its hypotheses. The audit checks the stated mathematical interfaces and their complete dependencies.

The umbrella is `RhoFloor.Track89.track89_master_capstone`. Each ordered conjunct is the exact type of its named constant and the proof leaf is that constant. The kernel audit checks both facts independently. See [the proof guide](PROOF_DRAFT.md) for the argument and [the verification record](TRACK89_LEAN_STATUS.md) for reproduction.

## All 220 component signatures

This is the complete output of `#check @RhoFloor.Track89.<name>` in capstone order with `format.width` set to 110 and `pp.proofs` enabled. A leading @ is printed by Lean where applicable.

```text
@RhoFloor.Track89.beta_comm : ∀ {n r : ℕ} (x y : RhoFloor.Track89.Input n r),
  RhoFloor.Track89.beta x y = RhoFloor.Track89.beta y x
@RhoFloor.Track89.beta_radical : ∀ {n r : ℕ},
  0 < n →
    ∀ (x : RhoFloor.Track89.Input n r), (∀ (y : RhoFloor.Track89.Input n r), RhoFloor.Track89.beta x y = 0) → x = 0
@RhoFloor.Track89.adjoint_iff : ∀ {n r : ℕ},
  2 ≤ n →
    ∀ (A B : RhoFloor.Track89.Input n r → RhoFloor.Track89.Input n r),
      RhoFloor.Track89.Adjoints A B ↔
        ∃ H K,
          (∀ (x : RhoFloor.Track89.Input n r), A x = (x.1 * H, K * x.2)) ∧
            ∀ (y : RhoFloor.Track89.Input n r), B y = (y.1 * K, H * y.2)
@RhoFloor.Track89.polar_scramble : ∀ {n r : ℕ}
  (L : RhoFloor.Track89.Input n r ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Input n r)
  (T : RhoFloor.Track89.Rect n n ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n) (x y : RhoFloor.Track89.Input n r),
  RhoFloor.Track89.polar (RhoFloor.Track89.scrambled L T) x y = T (RhoFloor.Track89.beta (L x) (L y))
@RhoFloor.Track89.scramble_adjoints : ∀ {n r : ℕ},
  2 ≤ n →
    ∀ (L : RhoFloor.Track89.Input n r ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Input n r)
      (T : RhoFloor.Track89.Rect n n ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n)
      (A B : RhoFloor.Track89.Input n r → RhoFloor.Track89.Input n r),
      (∀ (x y : RhoFloor.Track89.Input n r),
          RhoFloor.Track89.polar (RhoFloor.Track89.scrambled L T) (A x) y =
            RhoFloor.Track89.polar (RhoFloor.Track89.scrambled L T) x (B y)) ↔
        ∃ H K,
          (∀ (x : RhoFloor.Track89.Input n r), L (A x) = ((L x).1 * H, K * (L x).2)) ∧
            ∀ (y : RhoFloor.Track89.Input n r), L (B y) = ((L y).1 * K, H * (L y).2)
@RhoFloor.Track89.coeff_add : ∀ {σ : Type} (f g : Finset σ → RhoFloor.Track89.Bit) (S : Finset σ),
  RhoFloor.Track89.coefficient (f + g) S = RhoFloor.Track89.coefficient f S + RhoFloor.Track89.coefficient g S
@RhoFloor.Track89.coeff_sum : ∀ {σ I : Type} (A : Finset I) (f : I → Finset σ → RhoFloor.Track89.Bit) (S : Finset σ),
  RhoFloor.Track89.coefficient (fun T => ∑ i ∈ A, f i T) S = ∑ i ∈ A, RhoFloor.Track89.coefficient (f i) S
@RhoFloor.Track89.coeff_surj : ∀ {σ : Type} [DecidableEq σ] [Fintype σ],
  Function.Surjective RhoFloor.Track89.coefficient
@RhoFloor.Track89.coeff_bit : ∀ {σ : Type} [inst : DecidableEq σ] (x : σ) (f : Finset σ → RhoFloor.Track89.Bit)
  (S : Finset σ),
  RhoFloor.Track89.coefficient (fun T => RhoFloor.Track89.point T x * f T) S =
    if x ∈ S then RhoFloor.Track89.coefficient f S + RhoFloor.Track89.coefficient f (S.erase x) else 0
@RhoFloor.Track89.coeff_independent : ∀ {σ : Type} [inst : DecidableEq σ] (f : Finset σ → RhoFloor.Track89.Bit)
  (S : Finset σ), ∀ x ∈ S, (∀ (T : Finset σ), f (insert x T) = f T) → RhoFloor.Track89.coefficient f S = 0
@RhoFloor.Track89.coeff_degree : ∀ {σ : Type} [inst : DecidableEq σ] (p : RhoFloor.Track89.Polynomial σ) (S : Finset σ),
  MvPolynomial.totalDegree p < S.card → RhoFloor.Track89.coefficient (RhoFloor.Track89.evalBits p) S = 0
@RhoFloor.Track89.coeff_constant : ∀ {σ : Type} [DecidableEq σ] (c : RhoFloor.Track89.Bit) (S : Finset σ),
  0 < S.card → RhoFloor.Track89.coefficient (fun x => c) S = 0
@RhoFloor.Track89.pc_sum : ∀ {σ : Type} {d : ℕ} {F : RhoFloor.Track89.Polynomial σ → Prop} {I : Type} (s : Finset I)
  (f : I → RhoFloor.Track89.Polynomial σ),
  (∀ i ∈ s, RhoFloor.Track89.PC F d (f i)) → RhoFloor.Track89.PC F d (∑ i ∈ s, f i)
@RhoFloor.Track89.pc_multiply : ∀ {σ : Type} {d : ℕ} {F : RhoFloor.Track89.Polynomial σ → Prop}
  {p : RhoFloor.Track89.Polynomial σ},
  RhoFloor.Track89.PC F d p →
    ∀ (q : RhoFloor.Track89.Polynomial σ),
      MvPolynomial.totalDegree p + MvPolynomial.totalDegree q ≤ d → RhoFloor.Track89.PC F d (p * q)
@RhoFloor.Track89.binary_cancel : ∀ {σ : Type} (x : RhoFloor.Track89.Polynomial σ), x + x = 0
@RhoFloor.Track89.pc_clear : ∀ {σ : Type} {d : ℕ} {F : RhoFloor.Track89.Polynomial σ → Prop}
  {p q : RhoFloor.Track89.Polynomial σ},
  RhoFloor.Track89.PC F d (p + q) → RhoFloor.Track89.PC F d q → RhoFloor.Track89.PC F d p
@RhoFloor.Track89.missing_column : ∀ {m n : ℕ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit) {s : ℕ},
  s < Y.rank → ∀ (I : Fin s → Fin m), ∃ b j, Y.mulVec b j = 1 ∧ ∀ (i : Fin s), Y.mulVec b (I i) = 0
@RhoFloor.Track89.product_swap : ∀ {Ω : Type} (P : RhoFloor.Track89.LocalLaw Ω) {a b m : Ω → ℝ},
  RhoFloor.Track89.productTests P a b m → RhoFloor.Track89.productTests P b a m
@RhoFloor.Track89.implies_zero : ∀ {Ω : Type} (P : RhoFloor.Track89.LocalLaw Ω) {a b c : Ω → ℝ},
  P.lit a → P.lit b → P.lit c → P.E ((1 - a) * b) = 0 → P.E ((1 - b) * c) = 0 → P.E ((1 - a) * c) = 0
@RhoFloor.Track89.diagonal_zero : ∀ {Ω : Type} (P : RhoFloor.Track89.LocalLaw Ω) {a v w z m : Ω → ℝ},
  P.lit a →
    P.lit z →
      RhoFloor.Track89.productTests P a v m → RhoFloor.Track89.productTests P w z (1 - m) → P.E ((1 - a) * (1 - z)) = 0
@RhoFloor.Track89.off_diagonal : ∀ {Ω : Type} (P : RhoFloor.Track89.LocalLaw Ω) {a w z v m : Ω → ℝ},
  P.lit a →
    P.lit w →
      P.lit z →
        P.E ((1 - a) * (1 - w)) = 0 →
          RhoFloor.Track89.productTests P a v m → RhoFloor.Track89.productTests P w z m → P.E ((1 - a) * z) = 0
@RhoFloor.Track89.all_one : ∀ {Ω : Type} (P : RhoFloor.Track89.LocalLaw Ω) {n : ℕ},
  3 ≤ n →
    ∀ (U V W Z : Fin n → Ω → ℝ) (M : Fin n → Fin n → Ω → ℝ),
      (∀ (i : Fin n), P.lit (U i)) →
        (∀ (i : Fin n), P.lit (V i)) →
          (∀ (i : Fin n), P.lit (W i)) →
            (∀ (i : Fin n), P.lit (Z i)) →
              (∀ (i j : Fin n), RhoFloor.Track89.productTests P (U i) (V j) (M i j)) →
                (∀ (i j : Fin n), RhoFloor.Track89.productTests P (W i) (Z j) (if i = j then 1 - M i j else M i j)) →
                  ∀ (i : Fin n), P.E (1 - U i) = 0
@RhoFloor.Track89.sa_infeasible : ∀ {Ω : Type} (P : RhoFloor.Track89.LocalLaw Ω) {n : ℕ},
  3 ≤ n →
    ∀ (U V W Z : Fin n → Ω → ℝ) (M : Fin n → Fin n → Ω → ℝ),
      (∀ (i : Fin n), P.lit (U i)) →
        (∀ (i : Fin n), P.lit (V i)) →
          (∀ (i : Fin n), P.lit (W i)) →
            (∀ (i : Fin n), P.lit (Z i)) →
              (∀ (i j : Fin n), RhoFloor.Track89.productTests P (U i) (V j) (M i j)) →
                (∀ (i j : Fin n), RhoFloor.Track89.productTests P (W i) (Z j) (if i = j then 1 - M i j else M i j)) →
                  False
@RhoFloor.Track89.small_degree : ∀ {V : Type} [inst : DecidableEq V] (E : Finset (V × V)),
  E.card ≤ 4 →
    ∀ (x y : V),
      x ≠ y →
        (x, y) ∈ E →
          ∃ z,
            (RhoFloor.Track89.incident E z).Nonempty ∧
              (RhoFloor.Track89.incident (E.erase (y, x)) z).card ≤ 2 ∧ (z = x ∨ z = y)
@RhoFloor.Track89.three_color : ∀ {V : Type} [DecidableEq V] (E : Finset (V × V)),
  E.card ≤ 4 → (∀ e ∈ E, e.1 ≠ e.2) → ∃ f, ∀ e ∈ E, f e.1 ≠ f e.2
@RhoFloor.Track89.independent_strip : ∀ {n m r : ℕ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit),
  r < Y.rank →
    ∃ ι,
      ∀ (U : Matrix (Fin (r + 1)) (Fin r) RhoFloor.Track89.Bit),
        ∃ j, ∀ (v : Fin r → RhoFloor.Track89.Bit), ∃ i, Y (ι i) j ≠ U.mulVec v i
RhoFloor.Track89.sign_sum : ∀ (x : ℕ → RhoFloor.Track89.Bit) (k : ℕ),
  RhoFloor.Track89.signBit (∑ i ∈ Finset.range k, x i) = ∏ i ∈ Finset.range k, RhoFloor.Track89.signBit (x i)
@RhoFloor.Track89.strip_zero : ∀ {r : ℕ} {Ω : Type} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (P : Ω → ℝ) (x : ℕ → RhoFloor.Track89.Bit)
  (target : RhoFloor.Track89.Bit) (T : RhoFloor.Track89.StripTests E P x target r),
  target ≠ ∑ i ∈ Finset.range r, x i → E P = 0
@RhoFloor.Track89.sum_indicators : ∀ {Ω A : Type} [inst : Fintype A] [inst_1 : DecidableEq A] (read : Ω → A),
  ∑ a, RhoFloor.Track89.indicator read a = 1
@RhoFloor.Track89.wire_upper : ∀ {n m r : ℕ} {Ω : Type} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit),
  r < Y.rank →
    ∀ (E : (Ω → ℝ) →ₗ[ℝ] ℝ),
      E 1 = 1 →
        ∀ (rows : (Fin (r + 1) → Fin m) → Ω → Matrix (Fin (r + 1)) (Fin r) RhoFloor.Track89.Bit)
          (cols : Fin n → Ω → Fin r → RhoFloor.Track89.Bit),
          (∀ (ι : Fin (r + 1) → Fin m) (U : Matrix (Fin (r + 1)) (Fin r) RhoFloor.Track89.Bit) (j : Fin n)
              (v : Fin r → RhoFloor.Track89.Bit) (i : Fin (r + 1)),
              Nonempty
                (RhoFloor.Track89.StripTests E
                  (RhoFloor.Track89.indicator (rows ι) U * RhoFloor.Track89.indicator (cols j) v)
                  (RhoFloor.Track89.fixedBits U i v) (Y (ι i) j) r)) →
            False
@RhoFloor.Track89.binary_center : ∀ {r : ℕ} (A : RhoFloor.Track89.Rect r r),
  (∀ (B : RhoFloor.Track89.Rect r r), A * B = B * A) → A = 0 ∨ A = 1
@RhoFloor.Track89.orientation : ∀ {r : ℕ} (H K : RhoFloor.Track89.Rect r r),
  (∀ (B : RhoFloor.Track89.Rect r r), H * B = B * H) →
    (∀ (B : RhoFloor.Track89.Rect r r), K * B = B * K) → H ≠ K → H = 1 ∧ K = 0 ∨ H = 0 ∧ K = 1
@RhoFloor.Track89.inner_inverse : ∀ {r : ℕ} (A : RhoFloor.Track89.Rect r r), ∃ H, A * H * A = A
@RhoFloor.Track89.corner_step : ∀ {r : ℕ} (A : RhoFloor.Track89.Rect r r),
  A ≠ 0 →
    Matrix.rank A < r →
      ∃ H, A * H * A = A ∧ A * H * (A * H) = A * H ∧ A * H ≠ 0 ∧ (A * H).rank = Matrix.rank A ∧ (A * H).rank < r
@RhoFloor.Track89.primitive_chart : ∀ {n r : ℕ},
  r < n →
    ∀ (L : RhoFloor.Track89.Input n r ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Input n r)
      (T : RhoFloor.Track89.Rect n n ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n)
      (P Q : (RhoFloor.Track89.Rect n n)ˣ) (a b : Fin r → RhoFloor.Track89.Bit),
      b ⬝ᵥ a = 1 →
        have e := Matrix.vecMulVec a b;
        have x := fun i => L.symm (Matrix.vecMulVec (Matrix.col (↑P) i) b, 0);
        have y := fun j => L.symm (0, Matrix.vecMulVec a (Matrix.row (↑Q) j));
        have B := fun i j => RhoFloor.Track89.polar (RhoFloor.Track89.scrambled L T) (x i) (y j);
        e * e = e ∧
          (∀ (i : Fin n), (L (x i)).1 * e = (L (x i)).1) ∧
            (∀ (j : Fin n), e * (L (y j)).2 = (L (y j)).2) ∧
              (∀ (i j : Fin n), B i j = T (Matrix.vecMulVec (Matrix.col (↑P) i) (Matrix.row (↑Q) j))) ∧
                ∑ i, B i i = T ↑(P * Q) ∧
                  ∀ (z : RhoFloor.Track89.Input n r), RhoFloor.Track89.scrambled L T z ≠ ∑ i, B i i
@RhoFloor.Track89.cycle_avoid : ∀ {W V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  [inst_2 : DecidableEq W] (G : RhoFloor.Track89.SpinGram W V) (mux : Bool) {l : ℕ},
  0 < l →
    ∀ (v spare x y z : ℕ → W),
      v l = v 0 →
        (∀ i < l, v i ≠ v (i + 1) ∧ v i ≠ spare i ∧ v (i + 1) ≠ spare i) →
          (∀ i < l,
              ∀ (a : W),
                a = v i ∨ a = v (i + 1) ∨ a = spare i →
                  RhoFloor.Track89.matchedRows G mux a (x i) (y i) (z i) (RhoFloor.Track89.cycleTarget v spare i a)) →
            False
@RhoFloor.Track89.reduced_xor : ∀ {V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] (a b : V)
  (t u q : ℝ), ‖a‖ = 1 → ‖b‖ = 1 → t ^ 2 = 1 → u ^ 2 = 1 → q = t * inner ℝ a b → q = u → a = (t * u) • b
@RhoFloor.Track89.xor_identity : ∀ {ι : Type} [Fintype ι] [inst : DecidableEq ι] (a b c o : ι) (t : ℝ),
  a ≠ b → c ≠ o → Matrix.PosSemidef 1 ∧ 1 a b = t * 1 c o
@RhoFloor.Track89.point_rows : ∀ {W : Type} (f : W → Bool) (mux : Bool) (a x y z : W),
  RhoFloor.Track89.matchedRows (RhoFloor.Track89.pointGram f) mux a x y z
    (RhoFloor.Track89.matchedValue mux (f a) (f x) (f y) (f z))
@RhoFloor.Track89.cycle_missed : ∀ {W : Type} [inst : DecidableEq W] (mux : Bool) {l : ℕ},
  0 < l →
    ∀ (v spare x y z : ℕ → W),
      v l = v 0 →
        (∀ i < l, v i ≠ v (i + 1) ∧ v i ≠ spare i ∧ v (i + 1) ≠ spare i) →
          ∀ (f : W → Bool),
            ∃ i < l,
              ∃ a,
                (a = v i ∨ a = v (i + 1) ∨ a = spare i) ∧
                  RhoFloor.Track89.matchedValue mux (f a) (f (x i)) (f (y i)) (f (z i)) ≠
                    RhoFloor.Track89.cycleTarget v spare i a
@RhoFloor.Track89.degree_normalize : ∀ {m n r : ℕ} {Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit}
  {p : RhoFloor.Track89.Polynomial (RhoFloor.Track89.Slots m n r)} {s : ℤ} {f : RhoFloor.Track89.Chain m n r},
  RhoFloor.Track89.represents Y p f →
    s < ↑r →
      RhoFloor.Track89.low s (RhoFloor.Track89.transformed f) →
        ∃ g,
          RhoFloor.Track89.represents Y p g ∧
            RhoFloor.Track89.low (↑(MvPolynomial.totalDegree p) - 2) (RhoFloor.Track89.transformed g)
@RhoFloor.Track89.dynamic_normal_form : ∀ {m n r d : ℕ} {Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit}
  {p : RhoFloor.Track89.Polynomial (RhoFloor.Track89.Slots m n r)},
  1 ≤ r →
    d ≤ r + 1 →
      RhoFloor.Track89.PC (RhoFloor.Track89.uvSystem r Y) d p →
        ∃ f,
          RhoFloor.Track89.represents Y p f ∧
            RhoFloor.Track89.low (↑(MvPolynomial.totalDegree p) - 2) (RhoFloor.Track89.transformed f) ∧
              RhoFloor.Track89.low (↑r - 1) (RhoFloor.Track89.transformed f)
@RhoFloor.Track89.pc_lower : ∀ {m n r d : ℕ} {Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit},
  1 ≤ r → RhoFloor.Track89.PC (RhoFloor.Track89.uvSystem r Y) d 1 → r + 2 ≤ d
@RhoFloor.Track89.pc_exact : ∀ {m n r : ℕ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit),
  1 ≤ r → r < Y.rank → IsLeast {d | RhoFloor.Track89.PC (RhoFloor.Track89.uvSystem r Y) d 1} (r + 2)
@RhoFloor.Track89.atom_card : ∀ {m n r : ℕ} (i : RhoFloor.Track89.Label m n) (k : Fin r),
  Finset.card (RhoFloor.Track89.atomPair i k) = 2
@RhoFloor.Track89.low_add : ∀ {m n r : ℕ} {p q : RhoFloor.Track89.Chain m n r} {s : ℤ},
  RhoFloor.Track89.low s p → RhoFloor.Track89.low s q → RhoFloor.Track89.low s (p + q)
@RhoFloor.Track89.local_add : ∀ {m n r : ℕ} {C : Finset (Fin r)} {p q : RhoFloor.Track89.Chain m n r},
  RhoFloor.Track89.localZero C p → RhoFloor.Track89.localZero C q → RhoFloor.Track89.localZero C (p + q)
@RhoFloor.Track89.local_mono : ∀ {m n r : ℕ} {C : Finset (Fin r)} {p : RhoFloor.Track89.Chain m n r}
  {B : Finset (Fin r)}, RhoFloor.Track89.localZero C p → B ⊆ C → RhoFloor.Track89.localZero B p
@RhoFloor.Track89.d_apply : ∀ {m n r : ℕ} (J : Finset (RhoFloor.Track89.Label m n)) (p : RhoFloor.Track89.Chain m n r)
  (e : RhoFloor.Track89.Marks m n) (S : RhoFloor.Track89.Mono m n r),
  RhoFloor.Track89.diff J p e S =
    ∑ i ∈ J,
      ∑ k,
        if RhoFloor.Track89.atomPair i k ⊆ S then p (e + RhoFloor.Track89.mark i) (S \ RhoFloor.Track89.atomPair i k)
        else 0
@RhoFloor.Track89.d_add : ∀ {m n r : ℕ} (J : Finset (RhoFloor.Track89.Label m n)) (p q : RhoFloor.Track89.Chain m n r),
  RhoFloor.Track89.diff J (p + q) = RhoFloor.Track89.diff J p + RhoFloor.Track89.diff J q
@RhoFloor.Track89.d_z : ∀ {m n r : ℕ} (J : Finset (RhoFloor.Track89.Label m n)), RhoFloor.Track89.diff J 0 = 0
@RhoFloor.Track89.d_low : ∀ {m n r : ℕ} {p : RhoFloor.Track89.Chain m n r} {s : ℤ}
  (J : Finset (RhoFloor.Track89.Label m n)),
  RhoFloor.Track89.low s p → RhoFloor.Track89.low (s + 2) (RhoFloor.Track89.diff J p)
@RhoFloor.Track89.d_local : ∀ {m n r : ℕ} {C : Finset (Fin r)} {p : RhoFloor.Track89.Chain m n r}
  (J : Finset (RhoFloor.Track89.Label m n)),
  RhoFloor.Track89.localZero C p → RhoFloor.Track89.localZero C (RhoFloor.Track89.diff J p)
@RhoFloor.Track89.d_shift : ∀ {m n r : ℕ} (J : Finset (RhoFloor.Track89.Label m n)) (i : RhoFloor.Track89.Label m n)
  (p : RhoFloor.Track89.Chain m n r),
  RhoFloor.Track89.diff J (RhoFloor.Track89.shift i p) = RhoFloor.Track89.shift i (RhoFloor.Track89.diff J p)
@RhoFloor.Track89.d_square : ∀ {m n r : ℕ} (J : Finset (RhoFloor.Track89.Label m n)) (p : RhoFloor.Track89.Chain m n r),
  RhoFloor.Track89.diff J (RhoFloor.Track89.diff J p) = 0
RhoFloor.Track89.zero_sound : ∀ (E : ℕ → ℝ) (p : RhoFloor.Track89.Terms),
  RhoFloor.Track89.zeroCheck p = true → RhoFloor.Track89.ev E p = 0
RhoFloor.Track89.ev_append : ∀ (E : ℕ → ℝ) (p q : RhoFloor.Track89.Terms),
  RhoFloor.Track89.ev E (p ++ q) = RhoFloor.Track89.ev E p + RhoFloor.Track89.ev E q
@RhoFloor.Track89.row_sound : ∀ {n d : ℕ} {E : ℕ → ℝ},
  RhoFloor.Track89.wireRows n d E →
    ∀ (l : RhoFloor.Track89.Lift),
      RhoFloor.Track89.rowOK n d l = true → RhoFloor.Track89.ev E (RhoFloor.Track89.rowTerms n l) = 0
@RhoFloor.Track89.dual_value : ∀ {n d : ℕ} {E : ℕ → ℝ},
  RhoFloor.Track89.wireRows n d E →
    ∀ (roots : List RhoFloor.Track89.Root) (lifts : List RhoFloor.Track89.Lift) (c : ℤ),
      lifts.all (RhoFloor.Track89.rowOK n d) = true →
        RhoFloor.Track89.zeroCheck
              ((0, c) ::
                (List.flatMap RhoFloor.Track89.squareTerms roots ++ List.flatMap (RhoFloor.Track89.rowTerms n) lifts)) =
            true →
          RhoFloor.Track89.ev E (List.flatMap RhoFloor.Track89.squareTerms roots) = -↑c
@RhoFloor.Track89.dual_positive : ∀ {n : ℕ} {E : ℕ → ℝ},
  RhoFloor.Track89.wirePSD n E →
    ∀ (roots : List RhoFloor.Track89.Root),
      roots.all (RhoFloor.Track89.rootOK n) = true →
        0 ≤ RhoFloor.Track89.ev E (List.flatMap RhoFloor.Track89.squareTerms roots)
@RhoFloor.Track89.negative_3 : ∀ {E : ℕ → ℝ},
  RhoFloor.Track89.wireRows 3 3 E →
    RhoFloor.Track89.ev E (List.flatMap RhoFloor.Track89.squareTerms RhoFloor.Track89.roots3) / 9216 = -295 / 1024
@RhoFloor.Track89.refute_3 : ∀ {E : ℕ → ℝ}, RhoFloor.Track89.wireRows 3 3 E → RhoFloor.Track89.wirePSD 3 E → False
@RhoFloor.Track89.negative_4 : ∀ {E : ℕ → ℝ},
  RhoFloor.Track89.wireRows 4 2 E →
    RhoFloor.Track89.ev E (List.flatMap RhoFloor.Track89.squareTerms RhoFloor.Track89.roots4) / 110592 = -7 / 576
@RhoFloor.Track89.refute_4 : ∀ {E : ℕ → ℝ}, RhoFloor.Track89.wireRows 4 2 E → RhoFloor.Track89.wirePSD 4 E → False
@RhoFloor.Track89.shift_raise : ∀ {m n r : ℕ} (i : RhoFloor.Track89.Label m n) (p : RhoFloor.Track89.Chain m n r),
  RhoFloor.Track89.shift i (RhoFloor.Track89.raiseMark i p) = p
@RhoFloor.Track89.diff_noMark : ∀ {m n r : ℕ} {J : Finset (RhoFloor.Track89.Label m n)}
  {i : RhoFloor.Track89.Label m n},
  i ∉ J →
    ∀ (p : RhoFloor.Track89.Chain m n r),
      RhoFloor.Track89.diff (insert i J) (RhoFloor.Track89.noMark i p) =
        RhoFloor.Track89.noMark i (RhoFloor.Track89.diff J p)
@RhoFloor.Track89.square_zero_exact : ∀ {r : ℕ} (m n : ℕ) (C : Finset (Fin r)), RhoFloor.Track89.cycleExact m n C
@RhoFloor.Track89.forced_consistent : ∀ {W C I : Type} (P : RhoFloor.Track89.PathLaw W C I) (S : Set W) (t u : ℝ),
  RhoFloor.Track89.forced P S t → RhoFloor.Track89.forced P S u → t = u
@RhoFloor.Track89.lifted_tree : ∀ {W C I : Type} (P : RhoFloor.Track89.PathLaw W C I) (a b c w : W) (s : ℝ),
  P.gate a b c s → w ≠ a → w ≠ b → RhoFloor.Track89.extended P {a, b, w} = s * P.corr c w
@RhoFloor.Track89.changed_support : ∀ {W C I : Type} (P : RhoFloor.Track89.PathLaw W C I) (S : Set W),
  RhoFloor.Track89.extended P S ≠ P.old S →
    ∃ a b c w s, P.gate a b c s ∧ S = {a, b, w} ∧ P.color c = P.color w ∧ RhoFloor.Track89.extended P S = s * P.corr c w
@RhoFloor.Track89.product_unchanged : ∀ {W C I : Type} (P : RhoFloor.Track89.PathLaw W C I) (x y w : W),
  x ≠ y → P.color x = P.color y → RhoFloor.Track89.extended P {x, y, w} = P.old {x, y, w}
@RhoFloor.Track89.changed_positive : ∀ {W C I : Type} (P : RhoFloor.Track89.PathLaw W C I) (S : Set W),
  RhoFloor.Track89.extended P S ≠ P.old S →
    ∃ a b w,
      S = {a, b, w} ∧ ∀ (x y z : ℝ), x ^ 2 = 1 → y ^ 2 = 1 → z ^ 2 = 1 → 0 ≤ RhoFloor.Track89.fourierThree P a b w x y z
@RhoFloor.Track89.hyperbola_extension : ∀ {W C I : Type} (P : RhoFloor.Track89.PathLaw W C I),
  ∃ T,
    (∀ (a b c w : W) (s : ℝ), P.gate a b c s → w ≠ a → w ≠ b → T {a, b, w} = s * P.corr c w) ∧
      (∀ (x y w : W), x ≠ y → P.color x = P.color y → T {x, y, w} = P.old {x, y, w}) ∧
        ∀ (S : Set W),
          T S ≠ P.old S →
            ∃ a b w,
              S = {a, b, w} ∧
                ∀ (x y z : ℝ), x ^ 2 = 1 → y ^ 2 = 1 → z ^ 2 = 1 → 0 ≤ RhoFloor.Track89.fourierThree P a b w x y z
@RhoFloor.Track89.extract_low : ∀ {m n r : ℕ} {p : RhoFloor.Track89.Chain m n r} {s : ℤ}
  (i : RhoFloor.Track89.Label m n) (k : Fin r),
  RhoFloor.Track89.low s p → RhoFloor.Track89.low (s - 2) (RhoFloor.Track89.extractPair i k p)
@RhoFloor.Track89.pair_color : ∀ {m n r : ℕ} (i : RhoFloor.Track89.Label m n) (k : Fin r),
  ∀ x ∈ RhoFloor.Track89.atomPair i k, RhoFloor.Track89.color x = k
@RhoFloor.Track89.face_disjoint : ∀ {m n r : ℕ} {C : Finset (Fin r)} {k : Fin r} {S : RhoFloor.Track89.Mono m n r},
  RhoFloor.Track89.fits (C.erase k) S → ∀ (i : RhoFloor.Track89.Label m n), Disjoint S (RhoFloor.Track89.atomPair i k)
@RhoFloor.Track89.extract_cycle : ∀ {m n r : ℕ} {C : Finset (Fin r)} {J : Finset (RhoFloor.Track89.Label m n)}
  {p : RhoFloor.Track89.Chain m n r},
  RhoFloor.Track89.localZero C (RhoFloor.Track89.diff J p) →
    ∀ i ∈ J,
      ∀ k ∈ C,
        RhoFloor.Track89.localZero (C.erase k)
          (RhoFloor.Track89.shift i p + RhoFloor.Track89.diff J (RhoFloor.Track89.extractPair i k p))
@RhoFloor.Track89.prescribed : ∀ {n r : ℕ} (Y : Fin n → Fin n → RhoFloor.Track89.Bit)
  (a b c : RhoFloor.Track89.Wire n r),
  a ≠ b →
    a ≠ c →
      b ≠ c → RhoFloor.Track89.corrected Y a b c = RhoFloor.Track89.extended (RhoFloor.Track89.hyperLaw r Y) {a, b, c}
@RhoFloor.Track89.same_block : ∀ {n r : ℕ} (Y : Fin n → Fin n → RhoFloor.Track89.Bit)
  (a b c : RhoFloor.Track89.Wire n r),
  a.1 = b.1 →
    RhoFloor.Track89.corrected Y a b c =
      RhoFloor.Track89.average (RhoFloor.Track89.tensor RhoFloor.Track89.seedWeight) fun x =>
        RhoFloor.Track89.spinAt a x * RhoFloor.Track89.spinAt b x * RhoFloor.Track89.spinAt c x
@RhoFloor.Track89.lifted_parity : ∀ {n r : ℕ} (Y : Fin n → Fin n → RhoFloor.Track89.Bit)
  (a b c w : RhoFloor.Track89.Wire n r) (s : ℝ),
  RhoFloor.Track89.pathGate Y a b c s →
    RhoFloor.Track89.corrected Y a b w = s * (RhoFloor.Track89.hyperLaw r Y).corr c w
@RhoFloor.Track89.base_probability : ∀ {n r : ℕ} (Y : Fin n → Fin n → RhoFloor.Track89.Bit)
  (a b c : RhoFloor.Track89.Wire n r) (x y z : ℝ),
  x ^ 2 = 1 →
    y ^ 2 = 1 →
      z ^ 2 = 1 →
        RhoFloor.Track89.extended (RhoFloor.Track89.hyperLaw r Y) {a, b, c} = RhoFloor.Track89.initialThree {a, b, c} →
          0 ≤ RhoFloor.Track89.probThree Y a b c x y z
@RhoFloor.Track89.order_triple : ∀ {W : Type} (P : W → W → W → Prop),
  (∀ (x y z : W), P x y z → P y x z) →
    (∀ (x y z : W), P x y z → P x z y) →
      ∀ {a b c u v w : W}, {a, b, c} = {u, v, w} → u ≠ v → u ≠ w → v ≠ w → P u v w → P a b c
@RhoFloor.Track89.hyper_sa : ∀ {n r : ℕ} (Y : Fin n → Fin n → RhoFloor.Track89.Bit) (a b c : RhoFloor.Track89.Wire n r)
  (x y z : ℝ), x ^ 2 = 1 → y ^ 2 = 1 → z ^ 2 = 1 → 0 ≤ RhoFloor.Track89.probThree Y a b c x y z
@RhoFloor.Track89.bd_add : ∀ {m n r : ℕ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit)
  (p q : RhoFloor.Track89.Chain m n r),
  RhoFloor.Track89.bd Y (p + q) = RhoFloor.Track89.bd Y p + RhoFloor.Track89.bd Y q
@RhoFloor.Track89.bd_square : ∀ {m n r : ℕ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit)
  (p : RhoFloor.Track89.Chain m n r), RhoFloor.Track89.bd Y (RhoFloor.Track89.bd Y p) = 0
@RhoFloor.Track89.transform_add : ∀ {m n r : ℕ} (p q : RhoFloor.Track89.Chain m n r),
  RhoFloor.Track89.transformed (p + q) = RhoFloor.Track89.transformed p + RhoFloor.Track89.transformed q
@RhoFloor.Track89.principal_symbol : ∀ {m n r : ℕ} {s : ℤ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit)
  (p : RhoFloor.Track89.Chain m n r),
  RhoFloor.Track89.low s (RhoFloor.Track89.transformed p) →
    ∀ (e : RhoFloor.Track89.Marks m n) (S : RhoFloor.Track89.Mono m n r),
      s + 1 < ↑(Finset.card S) →
        RhoFloor.Track89.transformed (RhoFloor.Track89.bd Y p) e S =
          RhoFloor.Track89.diff Finset.univ (RhoFloor.Track89.transformed p) e S
@RhoFloor.Track89.bd_low : ∀ {m n r : ℕ} {s : ℤ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit)
  (p : RhoFloor.Track89.Chain m n r),
  RhoFloor.Track89.low s (RhoFloor.Track89.transformed p) →
    RhoFloor.Track89.low (s + 2) (RhoFloor.Track89.transformed (RhoFloor.Track89.bd Y p))
@RhoFloor.Track89.leading_cycle : ∀ {m n r : ℕ} {s : ℤ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit)
  (p : RhoFloor.Track89.Chain m n r),
  RhoFloor.Track89.low s (RhoFloor.Track89.transformed p) →
    RhoFloor.Track89.low (s + 1) (RhoFloor.Track89.transformed (RhoFloor.Track89.bd Y p)) →
      RhoFloor.Track89.localZero Finset.univ
        (RhoFloor.Track89.diff Finset.univ (RhoFloor.Track89.leading s (RhoFloor.Track89.transformed p)))
@RhoFloor.Track89.filtered_drop : ∀ {m n r : ℕ} {s : ℤ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit)
  (p : RhoFloor.Track89.Chain m n r),
  s < ↑r →
    RhoFloor.Track89.low s (RhoFloor.Track89.transformed p) →
      RhoFloor.Track89.low (s + 1) (RhoFloor.Track89.transformed (RhoFloor.Track89.bd Y p)) →
        ∃ q,
          RhoFloor.Track89.bd Y q = RhoFloor.Track89.bd Y p ∧
            RhoFloor.Track89.low (s - 1) (RhoFloor.Track89.transformed q)
@RhoFloor.Track89.make_frame : ∀ {r : ℕ} {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (Y : I → J → RhoFloor.Track89.Bit), Fintype.card I + Fintype.card J ≤ r → Nonempty (RhoFloor.Track89.Frame r Y)
@RhoFloor.Track89.sa_frames : ∀ {r d : ℕ} {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (Y : I → J → RhoFloor.Track89.Bit),
  2 * d ≤ r → Fintype.card I ≤ d → Fintype.card J ≤ d → Nonempty (RhoFloor.Track89.Frame r Y)
RhoFloor.Track89.gl_finite : ∀ (r : ℕ), Finite (RhoFloor.Track89.Changes r)
@RhoFloor.Track89.frame_checks : ∀ {r : ℕ} {I J : Type} [inst : Fintype (RhoFloor.Track89.Changes r)]
  {Y : I → J → RhoFloor.Track89.Bit} (F : RhoFloor.Track89.Frame r Y)
  (test : (I → Module.Dual RhoFloor.Track89.Bit (RhoFloor.Track89.Ambient r)) → (J → RhoFloor.Track89.Ambient r) → ℝ),
  (∀ (a : I → Module.Dual RhoFloor.Track89.Bit (RhoFloor.Track89.Ambient r)) (b : J → RhoFloor.Track89.Ambient r),
      (∀ (i : I) (j : J), (a i) (b j) = Y i j) → 0 ≤ test a b) →
    (RhoFloor.Track89.frameLaw F fun x x_1 => 1) = 1 ∧ 0 ≤ RhoFloor.Track89.frameLaw F test
@RhoFloor.Track89.frame_projection : ∀ {r : ℕ} {I J K L : Type} [inst : Fintype (RhoFloor.Track89.Changes r)]
  {Y : I → J → RhoFloor.Track89.Bit} [Fintype K] [Fintype L] (F : RhoFloor.Track89.Frame r Y) (u : K ↪ I) (v : L ↪ J)
  (G : RhoFloor.Track89.Frame r fun k l => Y (u k) (v l))
  (test : (K → Module.Dual RhoFloor.Track89.Bit (RhoFloor.Track89.Ambient r)) → (L → RhoFloor.Track89.Ambient r) → ℝ),
  (RhoFloor.Track89.frameLaw F fun a b => test (a ∘ ⇑u) (b ∘ ⇑v)) = RhoFloor.Track89.frameLaw G test
@RhoFloor.Track89.chain_twice : ∀ {m n r : ℕ} (p : RhoFloor.Track89.Chain m n r), p + p = 0
@RhoFloor.Track89.shift_add : ∀ {m n r : ℕ} (i : RhoFloor.Track89.Label m n) (p q : RhoFloor.Track89.Chain m n r),
  RhoFloor.Track89.shift i (p + q) = RhoFloor.Track89.shift i p + RhoFloor.Track89.shift i q
@RhoFloor.Track89.d_restrict : ∀ {m n r : ℕ} {C : Finset (Fin r)} {J : Finset (RhoFloor.Track89.Label m n)}
  {p : RhoFloor.Track89.Chain m n r},
  (∀ i ∈ J, RhoFloor.Track89.localZero C (RhoFloor.Track89.shift i p)) →
    RhoFloor.Track89.localZero C (RhoFloor.Track89.diff J p)
@RhoFloor.Track89.face_both : ∀ {m n r : ℕ} {C : Finset (Fin r)} {p q : RhoFloor.Track89.Chain m n r} {k l : Fin r},
  RhoFloor.Track89.localZero (C.erase l) p →
    RhoFloor.Track89.localZero (C.erase k) (p + q) → RhoFloor.Track89.localZero ((C.erase k).erase l) q
@RhoFloor.Track89.extend_face : ∀ {m n r : ℕ} {C A : Finset (Fin r)} {J : Finset (RhoFloor.Track89.Label m n)}
  {p : RhoFloor.Track89.Chain m n r} {s : ℤ},
  RhoFloor.Track89.low s p →
    (∀ k ∈ A, ∀ i ∈ J, RhoFloor.Track89.localZero (C.erase k) (RhoFloor.Track89.shift i p)) →
      ∃ v,
        RhoFloor.Track89.low s v ∧
          RhoFloor.Track89.localZero C (RhoFloor.Track89.diff J p + RhoFloor.Track89.diff J v) ∧
            ∀ k ∈ A, RhoFloor.Track89.localZero (Finset.univ.erase k) (RhoFloor.Track89.diff J v)
@RhoFloor.Track89.local_join : ∀ {m n r : ℕ} {C : Finset (Fin r)} {p q t : RhoFloor.Track89.Chain m n r},
  RhoFloor.Track89.localZero C (p + q) → RhoFloor.Track89.localZero C (q + t) → RhoFloor.Track89.localZero C (p + t)
@RhoFloor.Track89.weight_step : ∀ {m n : ℕ} {J : Finset (RhoFloor.Track89.Label m n)} {i : RhoFloor.Track89.Label m n},
  i ∈ J →
    ∀ (e : RhoFloor.Track89.Marks m n),
      RhoFloor.Track89.weightJ J (e + RhoFloor.Track89.mark i) = RhoFloor.Track89.weightJ J e + 1
@RhoFloor.Track89.weight_exists : ∀ {m n : ℕ} {J : Finset (RhoFloor.Track89.Label m n)}
  {e : RhoFloor.Track89.Marks m n}, RhoFloor.Track89.weightJ J e ≠ 0 → ∃ i ∈ J, ∃ t, e = t + RhoFloor.Track89.mark i
@RhoFloor.Track89.glue_faces : ∀ {m n r : ℕ} {C : Finset (Fin r)} {J : Finset (RhoFloor.Track89.Label m n)}
  {p : RhoFloor.Track89.Chain m n r} {s : ℤ},
  (∀ B ⊂ C, RhoFloor.Track89.cycleExact m n B) →
    s < ↑C.card →
      RhoFloor.Track89.low s p →
        (∀ k ∈ C,
            ∃ v,
              RhoFloor.Track89.low (s - 2) v ∧ RhoFloor.Track89.localZero (C.erase k) (p + RhoFloor.Track89.diff J v)) →
          ∃ v, RhoFloor.Track89.low (s - 2) v ∧ RhoFloor.Track89.localZero C (p + RhoFloor.Track89.diff J v)
RhoFloor.Track89.scale_ev : ∀ (E : ℕ → ℤ) (d : ℝ) (p : RhoFloor.Track89.Terms),
  RhoFloor.Track89.ev (fun x => ↑(E x) / d) p = ↑(RhoFloor.Track89.integerEv E p) / d
@RhoFloor.Track89.gram_positive : ∀ {n d : ℕ} (E : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (w : Fin d → ℝ),
  (∀ (k : Fin d), 0 ≤ w k) →
    (∀ (a b : ℕ),
        a ≤ 4 * n + n * n →
          b ≤ 4 * n + n * n → E (RhoFloor.Track89.tag a ||| RhoFloor.Track89.tag b) = ∑ k, w k * g a k * g b k) →
      RhoFloor.Track89.wirePSD n E
RhoFloor.Track89.zDot_real : ∀ (d : ℕ) (g : ℕ → ℕ → ℤ) (w : ℕ → ℤ) (a b : ℕ) (D : ℝ),
  ↑(RhoFloor.Track89.zDot d g w a b) / D = ∑ k, ↑(w ↑k) / D * ↑(g a ↑k) * ↑(g b ↑k)
@RhoFloor.Track89.gram_rank : ∀ {d n : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (w : Fin d → ℝ) (L : Matrix (Fin d) (Fin n) ℝ),
  L * X = 1 → (∀ (k : Fin d), w k ≠ 0) → (X * Matrix.diagonal w * X.transpose).rank = d
@RhoFloor.Track89.seed_normal : ∀ {n : ℕ}, ∑ x, RhoFloor.Track89.seedWeight x = 1
@RhoFloor.Track89.seed_pos : ∀ {n : ℕ} (x : RhoFloor.Track89.Seed n), 0 ≤ RhoFloor.Track89.seedWeight x
@RhoFloor.Track89.spin_unit : ∀ {n r : ℕ} (a : RhoFloor.Track89.Wire n r) (x : RhoFloor.Track89.Seed n),
  RhoFloor.Track89.spinValue a x ^ 2 = 1
@RhoFloor.Track89.seed_factor : ∀ {n : ℕ} (f g : (Fin n → Bool) → ℝ) (h : (Fin n × Fin n → Bool) → ℝ),
  (RhoFloor.Track89.average RhoFloor.Track89.seedWeight fun x => f x.1 * g x.2.1 * h x.2.2) =
    RhoFloor.Track89.average (RhoFloor.Track89.tensor (RhoFloor.Track89.coin (2 / 3))) f *
        RhoFloor.Track89.average (RhoFloor.Track89.tensor (RhoFloor.Track89.coin (3 / 4))) g *
      RhoFloor.Track89.average (RhoFloor.Track89.tensor (RhoFloor.Track89.coin (1 / 2))) h
@RhoFloor.Track89.mask_fair : ∀ {n r : ℕ} (a : RhoFloor.Track89.Wire n r),
  RhoFloor.Track89.isMask a → RhoFloor.Track89.average RhoFloor.Track89.seedWeight (RhoFloor.Track89.spinValue a) = 0
@RhoFloor.Track89.local_normal : ∀ {n r d : ℕ} (Y : Fin n → Fin n → RhoFloor.Track89.Bit) (hr : 2 * d ≤ r)
  [inst : Fintype (RhoFloor.Track89.Changes r)] (I J : Finset (Fin n)) (hi : I.card ≤ d) (hj : J.card ≤ d)
  (f : (↥I → Module.Dual RhoFloor.Track89.Bit (RhoFloor.Track89.Ambient r)) → (↥J → RhoFloor.Track89.Ambient r) → ℝ),
  (∀ (a : ↥I → Module.Dual RhoFloor.Track89.Bit (RhoFloor.Track89.Ambient r)) (b : ↥J → RhoFloor.Track89.Ambient r),
      0 ≤ f a b) →
    (RhoFloor.Track89.localAverage Y I J hi hj hr fun x x_1 => 1) = 1 ∧
      0 ≤ RhoFloor.Track89.localAverage Y I J hi hj hr f
@RhoFloor.Track89.local_consistent : ∀ {n r d : ℕ} (Y : Fin n → Fin n → RhoFloor.Track89.Bit) (hr : 2 * d ≤ r)
  [inst : Fintype (RhoFloor.Track89.Changes r)] (I J K L : Finset (Fin n)) (hi : I.card ≤ d) (hj : J.card ≤ d)
  (u : K ⊆ I) (v : L ⊆ J)
  (f : (↥K → Module.Dual RhoFloor.Track89.Bit (RhoFloor.Track89.Ambient r)) → (↥L → RhoFloor.Track89.Ambient r) → ℝ),
  (RhoFloor.Track89.localAverage Y I J hi hj hr fun a b =>
      f (a ∘ ⇑(RhoFloor.Track89.includeLabels u)) (b ∘ ⇑(RhoFloor.Track89.includeLabels v))) =
    RhoFloor.Track89.localAverage Y K L (LE.le.trans (Finset.card_le_card u) hi)
      (LE.le.trans (Finset.card_le_card v) hj) hr f
@RhoFloor.Track89.local_lift : ∀ {n r d : ℕ} (Y : Fin n → Fin n → RhoFloor.Track89.Bit) (hr : 2 * d ≤ r)
  [inst : Fintype (RhoFloor.Track89.Changes r)] (I J : Finset (Fin n)) (hi : I.card ≤ d) (hj : J.card ≤ d) (i : ↥I)
  (j : ↥J) (test : Module.Dual RhoFloor.Track89.Bit (RhoFloor.Track89.Ambient r) → RhoFloor.Track89.Ambient r → ℝ)
  (multiplier :
    (↥I → Module.Dual RhoFloor.Track89.Bit (RhoFloor.Track89.Ambient r)) → (↥J → RhoFloor.Track89.Ambient r) → ℝ),
  (∀ (a : Module.Dual RhoFloor.Track89.Bit (RhoFloor.Track89.Ambient r)) (b : RhoFloor.Track89.Ambient r),
      a b = Y ↑i ↑j → test a b = 0) →
    (RhoFloor.Track89.localAverage Y I J hi hj hr fun x y => multiplier x y * test (x i) (y j)) = 0
@RhoFloor.Track89.label_budget : ∀ {n d : ℕ} {W : Type} (row col : W → Fin n) (i j : Fin n) (S : Finset W),
  S.card + 1 ≤ d → (insert i (Finset.image row S)).card ≤ d ∧ (insert j (Finset.image col S)).card ≤ d
@RhoFloor.Track89.sa_pair : ∀ {n : ℕ} (a b : RhoFloor.Track89.Port n),
  RhoFloor.Track89.couple a b = RhoFloor.Track89.couple b a ∧
    RhoFloor.Track89.couple a a = RhoFloor.Track89.singleMean a ∧
      RhoFloor.Track89.pairLaw (RhoFloor.Track89.singleMean a) (RhoFloor.Track89.singleMean b)
        (RhoFloor.Track89.couple a b)
@RhoFloor.Track89.sa_two_rows : ∀ {n : ℕ} (i j : Fin n) (p : Bool),
  have a := RhoFloor.Track89.Port.input false p i;
  have b := RhoFloor.Track89.Port.input true p j;
  have c := RhoFloor.Track89.Port.mask i j;
  have z := if p = true ∧ i = j then 1 - RhoFloor.Track89.singleMean c else RhoFloor.Track89.singleMean c;
  RhoFloor.Track89.couple a b = z ∧
    (if p = true ∧ i = j then RhoFloor.Track89.singleMean a - RhoFloor.Track89.couple a c
        else RhoFloor.Track89.couple a c) =
        z ∧
      (if p = true ∧ i = j then RhoFloor.Track89.singleMean b - RhoFloor.Track89.couple b c
        else RhoFloor.Track89.couple b c) =
        z
@RhoFloor.Track89.sa_implication : ∀ {V : Type} (E : RhoFloor.Track89.EventData V) (A B P Z M : V),
  E.D A P = 0 → E.tri A P Z = E.meet A M → E.meet A M = 0 → E.D A B = E.meet A Z → E.D A B = 0
@RhoFloor.Track89.sa_chain : ∀ {n : ℕ} {V : Type} (E : RhoFloor.Track89.EventData V) (U Z : Fin n → V) (i j k : Fin n),
  i ≠ j →
    j ≠ k →
      k ≠ i →
        (∀ (a b : Fin n), a ≠ b → E.D (U a) (Z b) = 0) →
          (∀ (a b : Fin n), a ≠ b → E.D (Z a) (U b) = 0) → E.meet (U i) (Z i) = 0 → E.mass (U i) = 0
@RhoFloor.Track89.sa_three : ∀ {n : ℕ} {V : Type} (E : RhoFloor.Track89.EventData V),
  3 ≤ n →
    ∀ (U Z W V' : Fin n → V),
      (∀ (A B : Fin n → V),
          A = U ∧ B = Z ∨ A = Z ∧ B = U ∨ A = W ∧ B = V' ∨ A = V' ∧ B = W →
            (∀ (i : Fin n), E.meet (A i) (B i) = 0) ∧
              ∀ (i j : Fin n),
                i ≠ j →
                  ∃ P z m,
                    E.D (A i) P = 0 ∧
                      E.tri (A i) P z = E.meet (A i) m ∧ E.meet (A i) m = 0 ∧ E.D (A i) (B j) = E.meet (A i) z) →
        (∀ (i : Fin n), 1 ≤ E.mass (U i) + E.mass (Z i) + E.mass (W i) + E.mass (V' i)) → False
@RhoFloor.Track89.gram_sign : ∀ {W V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  (G : RhoFloor.Track89.SpinGram W V) (a b c d : Option W) (s : ℝ),
  ‖G.pair a b - s • G.pair a c‖ ^ 2 = ‖G.pair d b - s • G.pair d c‖ ^ 2
@RhoFloor.Track89.gram_force : ∀ {W V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  (G : RhoFloor.Track89.SpinGram W V) (a b c d : Option W) (s : ℝ),
  G.pair a b = s • G.pair a c → G.pair d b = s • G.pair d c
@RhoFloor.Track89.mux_force : ∀ {W V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  (G : RhoFloor.Track89.SpinGram W V) {a b x y z : W} {s : ℝ},
  s ^ 2 = 1 →
    RhoFloor.Track89.muxRows G a x y z s →
      RhoFloor.Track89.muxRows G b x y z (-s) →
        ∀ (i : W) (t : ℝ),
          RhoFloor.Track89.muxRows G i x y z t → RhoFloor.Track89.twoSpin G x i = t • RhoFloor.Track89.singleSpin G z
@RhoFloor.Track89.and_force : ∀ {W V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  (G : RhoFloor.Track89.SpinGram W V) {a b x y z : W} {s : ℝ},
  s ^ 2 = 1 →
    RhoFloor.Track89.andRows G a x y z s →
      RhoFloor.Track89.andRows G b x y z (-s) →
        ∀ (i : W) (t : ℝ),
          RhoFloor.Track89.andRows G i x y z t →
            t ^ 2 = 1 → RhoFloor.Track89.singleSpin G i = t • RhoFloor.Track89.twoSpin G y z
@RhoFloor.Track89.matched_link : ∀ {W V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  (G : RhoFloor.Track89.SpinGram W V) {a b i j x y z : W} {s t u : ℝ} (mux : Bool),
  s ^ 2 = 1 →
    t ^ 2 = 1 →
      u ^ 2 = 1 →
        RhoFloor.Track89.matchedRows G mux a x y z s →
          RhoFloor.Track89.matchedRows G mux b x y z (-s) →
            RhoFloor.Track89.matchedRows G mux i x y z t →
              RhoFloor.Track89.matchedRows G mux j x y z u →
                RhoFloor.Track89.singleSpin G i = (t * u) • RhoFloor.Track89.singleSpin G j
@RhoFloor.Track89.matched_cycle : ∀ {W V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  (G : RhoFloor.Track89.SpinGram W V) {l : ℕ} (v : ℕ → W) (s : ℕ → ℝ),
  v l = v 0 →
    ∏ i ∈ Finset.range l, s i = -1 →
      (∀ i < l, RhoFloor.Track89.singleSpin G (v i) = s i • RhoFloor.Track89.singleSpin G (v (i + 1))) → False
@RhoFloor.Track89.minor_degree : ∀ {m r s : ℕ} {σ : Type} (U : Matrix (Fin m) (Fin r) (RhoFloor.Track89.Polynomial σ)),
  (∀ (i : Fin m) (k : Fin r), MvPolynomial.totalDegree (U i k) ≤ 1) →
    ∀ (I : Fin s → Fin m) (K : Fin s → Fin r), MvPolynomial.totalDegree (RhoFloor.Track89.uvMinor U I K) ≤ s
@RhoFloor.Track89.expand_minor : ∀ {m r s : ℕ} {σ : Type} (U : Matrix (Fin m) (Fin r) (RhoFloor.Track89.Polynomial σ))
  (I : Fin (s + 1) → Fin m) (K : Fin s → Fin r) (k : Fin r),
  RhoFloor.Track89.uvMinor U I (RhoFloor.Track89.prepend k K) =
    ∑ i, U (I i) k * RhoFloor.Track89.uvMinor U (I ∘ i.succAbove) K
@RhoFloor.Track89.descent_identity : ∀ {m n r s : ℕ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit)
  (b : Fin n → RhoFloor.Track89.Bit) (I : Fin s → Fin m) (K : Fin s → Fin r) (j : Fin m),
  Y.mulVec b j = 1 →
    (∀ (i : Fin s), Y.mulVec b (I i) = 0) →
      have J := RhoFloor.Track89.prepend j I;
      have U := RhoFloor.Track89.leftVars m n r;
      ∑ i, RhoFloor.Track89.rowForm Y r b (J i) * RhoFloor.Track89.uvMinor U (J ∘ i.succAbove) K =
        RhoFloor.Track89.uvMinor U I K +
          ∑ k, RhoFloor.Track89.uvMinor U J (RhoFloor.Track89.prepend k K) * RhoFloor.Track89.newColumn m r b k
@RhoFloor.Track89.minor_descent : ∀ {m n r s : ℕ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit),
  r < Y.rank →
    ∀ (I : Fin s → Fin m) (K : Fin s → Fin r),
      RhoFloor.Track89.PC (RhoFloor.Track89.uvSystem r Y) (r + 2)
        (RhoFloor.Track89.uvMinor (RhoFloor.Track89.leftVars m n r) I K)
@RhoFloor.Track89.pc_upper : ∀ {m n r : ℕ} (Y : Matrix (Fin m) (Fin n) RhoFloor.Track89.Bit),
  r < Y.rank → RhoFloor.Track89.PC (RhoFloor.Track89.uvSystem r Y) (r + 2) 1
@RhoFloor.Track89.opposite_pairs : ∀ {Ω : Type} (P : RhoFloor.Track89.RowPair Ω) (i j k : Fin 3),
  i ≠ j →
    i ≠ k →
      j ≠ k →
        P.moment (RhoFloor.Track89.crossSpin P i * RhoFloor.Track89.crossSpin P j) =
          -P.moment (RhoFloor.Track89.crossSpin P k)
@RhoFloor.Track89.opposite_square : ∀ {Ω : Type} (P : RhoFloor.Track89.RowPair Ω) (t : ℝ),
  RhoFloor.Track89.rowSquare P t =
    3 + t ^ 2 -
      (2 + 2 * t) *
        (P.moment (RhoFloor.Track89.crossSpin P 0) + P.moment (RhoFloor.Track89.crossSpin P 1) +
          P.moment (RhoFloor.Track89.crossSpin P 2))
@RhoFloor.Track89.fixed_pairs : ∀ {Ω : Type} (P : RhoFloor.Track89.RowPair Ω),
  (∀ (i : Fin 3), P.moment (RhoFloor.Track89.crossSpin P i) = 1 / 2) → RhoFloor.Track89.rowSquare P (3 / 2) = -9 / 4
@RhoFloor.Track89.opposite_limit : ∀ {Ω : Type} (P : RhoFloor.Track89.RowPair Ω),
  0 ≤ RhoFloor.Track89.rowSquare P 1 →
    P.moment (RhoFloor.Track89.crossSpin P 0) + P.moment (RhoFloor.Track89.crossSpin P 1) +
        P.moment (RhoFloor.Track89.crossSpin P 2) ≤
      1
@RhoFloor.Track89.no_homogeneous : ∀ {Ω : Type} (P : RhoFloor.Track89.RowPair Ω) {Ω' : Type}
  (Q : RhoFloor.Track89.RowPair Ω') (u v : ℝ),
  0 ≤ u →
    u * v = 1 / 2 →
      (∀ (i : Fin 3), P.moment (RhoFloor.Track89.crossSpin P i) = 2 * v - 1) →
        (∀ (i : Fin 3), Q.moment (RhoFloor.Track89.crossSpin Q i) = 2 * u - 1) →
          0 ≤ RhoFloor.Track89.rowSquare P 1 → 0 ≤ RhoFloor.Track89.rowSquare Q 1 → False
RhoFloor.Track89.fourier_budget : ∀ (w c : ℝ),
  (∀ (a b : ℝ), a ^ 2 = 1 → b ^ 2 = 1 → 0 ≤ 1 + a * w + b * c) → |w| + |c| ≤ 1
RhoFloor.Track89.triple_probability : ∀ (w c a b t σ : ℝ),
  |w| + |c| ≤ 1 → a ^ 2 = 1 → b ^ 2 = 1 → t ^ 2 = 1 → σ ^ 2 = 1 → 0 ≤ (1 + t * w + a * b * t * σ * c) / 8
RhoFloor.Track89.hyperbola_pivots : (3 / 4) ^ 2 * (8 / 9) + (2 / 3) ^ 2 * (3 / 4) + 1 / 6 = 1 ∧
  1 / 6 ≤ 8 / 9 ∧ 1 / 6 ≤ 3 / 4 ∧ 1 / 6 ≤ 1 ∧ (3 / 4) ^ 2 * (8 / 9) = 1 / 2 ∧ (2 / 3) ^ 2 * (3 / 4) = 1 / 3
RhoFloor.Track89.p5_quadratic : ∀ (i j k : Fin 8) (t : RhoFloor.Track89.Bit),
  MvPolynomial.totalDegree (RhoFloor.Track89.p5Equation i j k t) ≤ 2
RhoFloor.Track89.p5_refutation : ∀ (y : Fin 4 → RhoFloor.Track89.Bit),
  y 0 + y 1 + y 2 + y 3 = 1 → RhoFloor.Track89.PC (RhoFloor.Track89.oddSystem y) 2 1
RhoFloor.Track89.product_affine : ∀ (a b c d : ℝ),
  (∀ (x y : ℝ), x * x = x → y * y = y → a + b * x + c * y + d * (x * y) = 0) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
RhoFloor.Track89.parity_affine : ∀ (a b c d s : ℝ),
  s ^ 2 = 1 →
    (∀ (x y : ℝ), x * x = 1 → y * y = 1 → a + b * x + c * y + d * (s * x * y) = 0) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
@RhoFloor.Track89.path_unique : ∀ {n r : ℕ} {Y : Fin n → Fin n → RhoFloor.Track89.Bit}
  {a b c x y z : RhoFloor.Track89.Wire n r} {s t : ℝ},
  RhoFloor.Track89.pathGate Y a b c s →
    RhoFloor.Track89.pathGate Y x y z t → x ∈ {a, b, c} → y ∈ {a, b, c} → z ∈ {a, b, c} ∧ s = t
@RhoFloor.Track89.initial_zero : ∀ {n r : ℕ} (a b w : RhoFloor.Track89.Wire n r),
  RhoFloor.Track89.isMask a →
    RhoFloor.Track89.isMask b → a.1 ≠ b.1 → w ≠ a → w ≠ b → RhoFloor.Track89.initialThree {a, b, w} = 0
@RhoFloor.Track89.product_literal : ∀ {n r : ℕ} (k : RhoFloor.Track89.Slot r),
  ¬RhoFloor.Track89.privateIndex k →
    ∀ (i j : Fin n) (x : RhoFloor.Track89.Draw n r),
      2 * RhoFloor.Track89.spinAt (k, some i, some j) x =
        1 + RhoFloor.Track89.spinAt (k, some i, none) x + RhoFloor.Track89.spinAt (k, none, some j) x -
          RhoFloor.Track89.spinAt (k, some i, none) x * RhoFloor.Track89.spinAt (k, none, some j) x
@RhoFloor.Track89.hyper_psd : ∀ {n r : ℕ} (c : ℝ) (a : RhoFloor.Track89.Wire n r → ℝ),
  0 ≤
    RhoFloor.Track89.average (RhoFloor.Track89.tensor RhoFloor.Track89.seedWeight) fun x =>
      (c + ∑ i, a i * RhoFloor.Track89.spinAt i x) ^ 2
@RhoFloor.Track89.hyper_pair : ∀ {n r : ℕ} (Y : Fin n → Fin n → RhoFloor.Track89.Bit) (a b : RhoFloor.Track89.Wire n r),
  RhoFloor.Track89.isMask a → a.1 ≠ b.1 → (RhoFloor.Track89.hyperLaw r Y).corr a b = 0
@RhoFloor.Track89.path_present : ∀ {n r : ℕ} (Y : Fin n → Fin n → RhoFloor.Track89.Bit) (i j : Fin n) (g : ℕ)
  (h : g + 3 ≤ r),
  have p := (some i, some j);
  have a := (⟨2 * g, RhoFloor.Track89.path_present._proof_2 g h⟩, p);
  have b := (⟨2 * g + 1, RhoFloor.Track89.path_present._proof_4 g h⟩, p);
  have c := (⟨2 * g + 2, RhoFloor.Track89.path_present._proof_6 g h⟩, p);
  have s := RhoFloor.Track89.pathSign Y r p g;
  RhoFloor.Track89.pathGate Y a b c s ∧ RhoFloor.Track89.pathGate Y b c a s ∧ RhoFloor.Track89.pathGate Y c a b s
@RhoFloor.Track89.syndrome_eval : ∀ {A B : Type} (W : RhoFloor.Track89.TwinWord A B) (e : A × B),
  e ∈ RhoFloor.Track89.syndrome W ↔ RhoFloor.Track89.targetBit W e true + RhoFloor.Track89.targetBit W e false = 1
@RhoFloor.Track89.pin_equivalence : ∀ {A B : Type} (R : A → B → Prop) (W : RhoFloor.Track89.TwinWord A B),
  RhoFloor.Track89.fullTwinHit R W ↔ RhoFloor.Track89.twinHit R (RhoFloor.Track89.syndrome W)
@RhoFloor.Track89.weight_transfer : ∀ {A B : Type} (R : A → B → Prop),
  IsLeast (RhoFloor.Track89.missedWeights R) 5 → IsLeast (RhoFloor.Track89.twinWeights R) 5
RhoFloor.Track89.twin_projective_weight : ∀ (K : Type) [inst : Field K] [Finite K],
  IsLeast (RhoFloor.Track89.twinWeights fun a b => a ∈ b) 5
@RhoFloor.Track89.twin_hexagon : ∀ {A B : Type} (R : A → B → Prop) (P : Finset (A × B)) (a b c : A) (d e f : B),
  R a d →
    R b d →
      R b e →
        R c e →
          R c f →
            R a f →
              (∀ z ∈ P, R z.1 z.2) →
                (a, d) ∈ P →
                  (b, d) ∉ P →
                    (b, e) ∉ P →
                      (c, e) ∉ P →
                        (c, f) ∉ P →
                          (a, f) ∉ P →
                            RhoFloor.Track89.activeL P b →
                              RhoFloor.Track89.activeL P c →
                                RhoFloor.Track89.activeR P e →
                                  RhoFloor.Track89.activeR P f → ¬RhoFloor.Track89.twinHit R P
RhoFloor.Track89.plane_witness : ∀ (A B : Type) [inst : Membership A B] [Configuration.ProjectivePlane A B] [Finite A]
  [Finite B], ∃ P, P.card ≤ 5 ∧ (∀ z ∈ P, z.1 ∈ z.2) ∧ ¬RhoFloor.Track89.twinHit (fun a b => a ∈ b) P
RhoFloor.Track89.plane_minimum : ∀ (A B : Type) [inst : Membership A B] [Configuration.ProjectivePlane A B] [Finite A]
  [Finite B], IsLeast (RhoFloor.Track89.missedWeights fun a b => a ∈ b) 5
RhoFloor.Track89.projective_minimum : ∀ (K : Type) [inst : Field K] [Finite K],
  IsLeast (RhoFloor.Track89.missedWeights fun a b => a ∈ b) 5
@RhoFloor.Track89.unit_probe : ∀ {n r : ℕ} (i j : Fin n) (k l : Fin r),
  RhoFloor.Track89.beta (RhoFloor.Track89.probeU i k) (RhoFloor.Track89.probeV l j) =
    if k = l then Matrix.single i j 1 else 0
@RhoFloor.Track89.polar_lower : ∀ {n r : ℕ}
  (L : RhoFloor.Track89.Input n r ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Input n r)
  (T : RhoFloor.Track89.Rect n n ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n)
  (H : RhoFloor.Track89.Rect n n →ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Bit),
  H ≠ 0 → 2 * r ≤ (RhoFloor.Track89.polarTable fun x => H (RhoFloor.Track89.scrambled L T x)).rank
@RhoFloor.Track89.p5_rank : ∀ {n : ℕ} (a b c d e : Fin n),
  (RhoFloor.Track89.polarTable (RhoFloor.Track89.goldreich a b c d e)).rank ≤ 2
@RhoFloor.Track89.p5_separation : ∀ {n r : ℕ},
  2 ≤ r →
    ∀ (L : RhoFloor.Track89.Input n r ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Input n r)
      (T : RhoFloor.Track89.Rect n n ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n)
      (H : RhoFloor.Track89.Rect n n →ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Bit),
      H ≠ 0 →
        ∀ {m : ℕ} (a b c d e : Fin m)
          (A : RhoFloor.Track89.Input n r ≃ₗ[RhoFloor.Track89.Bit] Fin m → RhoFloor.Track89.Bit),
          (fun x => H (RhoFloor.Track89.scrambled L T x)) ≠ fun x => RhoFloor.Track89.goldreich a b c d e (A x)
RhoFloor.Track89.p5_odd : ∀ (x : Fin 8 → RhoFloor.Track89.Bit) (y : Fin 4 → RhoFloor.Track89.Bit),
  y 0 + y 1 + y 2 + y 3 = 1 →
    RhoFloor.Track89.goldreich 0 1 2 6 7 x - y 0 + (RhoFloor.Track89.goldreich 0 3 4 6 7 x - y 1) +
          (RhoFloor.Track89.goldreich 1 3 5 6 7 x - y 2) +
        (RhoFloor.Track89.goldreich 2 4 5 6 7 x - y 3) =
      1
@RhoFloor.Track89.p5_family : ∀ {n : ℕ} {J : Type} [Nonempty J] (a b c d e : J → Fin n),
  ∃ H,
    H ≠ 0 ∧
      (RhoFloor.Track89.polarTable fun x =>
            H fun i => RhoFloor.Track89.goldreich (a i) (b i) (c i) (d i) (e i) x).rank ≤
        2
RhoFloor.Track89.grid_bounds : ∀ (x : ℚ), x ≤ RhoFloor.Track89.grid x ∧ RhoFloor.Track89.grid x < x + 1 / 10000
RhoFloor.Track89.branch_bounds : ∀ (q : ℚ),
  have b := RhoFloor.Track89.tailPrice q;
  have A := 3 * (RhoFloor.Track89.pinPrice + b) - 1 - 2189 / 1000;
  have c := 4 * (RhoFloor.Track89.pinPrice + b) ^ 2;
  0 < b ∧
    0 < 943 / 100 * q ^ 2 + (A - c / b) * q + 1 ∧
      0 <
        943 / 100 * b * q ^ 2 + (A * b + 943 / 100 * RhoFloor.Track89.pinPrice - c) * q + A * RhoFloor.Track89.pinPrice
@RhoFloor.Track89.directional_prices : ∀ {q : ℚ},
  0 < q →
    have b := RhoFloor.Track89.tailPrice q;
    have a := RhoFloor.Track89.grid (RhoFloor.Track89.optimum b q);
    have δ := 4 * (RhoFloor.Track89.pinPrice + b) ^ 2 - a * b;
    0 < b ∧
      0 < a ∧
        δ * q ≤ b ∧
          δ * q ≤ a * RhoFloor.Track89.pinPrice ∧
            a ≤ 3 * (RhoFloor.Track89.pinPrice + b) - 1 - 2189 / 1000 + 943 / 100 * q + 1 / 10000 ∧
              a ≤ 4 * (RhoFloor.Track89.pinPrice + b) ^ 2 / b + 1 / 10000
@RhoFloor.Track89.equal_loss : ∀ {q t : ℚ},
  0 < q →
    t = 1 ∨ t = 3 →
      have b := RhoFloor.Track89.tailPrice q;
      have a := RhoFloor.Track89.grid (RhoFloor.Track89.optimum b q);
      1 + a + (RhoFloor.Track89.pinPrice + b) * t ^ 2 - 4 * (RhoFloor.Track89.pinPrice + b) * t =
          1 + a - 3 * (RhoFloor.Track89.pinPrice + b) ∧
        1 + a - 3 * (RhoFloor.Track89.pinPrice + b) ≤ 943 / 100 * q - 2189 / 1000 + 1 / 10000
@RhoFloor.Track89.price_budget : ∀ {d N : ℕ},
  0 < d → 4309 * d ≤ 1000 * N → (1 / 10000 + 943 / 100) * ↑d - (2189 / 1000 - 1 / 10000) * ↑N < 0
@RhoFloor.Track89.uv_rank : ∀ {I : Type} {r n : ℕ} (U : Matrix I (Fin r) RhoFloor.Track89.Bit)
  (V : Matrix (Fin r) (Fin n) RhoFloor.Track89.Bit), (U * V).rank ≤ r
@RhoFloor.Track89.dependent_rows : ∀ {I : Type} {r n : ℕ} (U : Matrix I (Fin r) RhoFloor.Track89.Bit)
  (V : Matrix (Fin r) (Fin n) RhoFloor.Track89.Bit) (e : Fin (r + 1) → I),
  ∃ a, a ≠ 0 ∧ ∀ (j : Fin n), ∑ i, a i * (U * V) (e i) j = 0
@RhoFloor.Track89.block_lower : ∀ {I : Type} {r n w s : ℕ} (Y : Matrix I (Fin n) RhoFloor.Track89.Bit)
  (e : Fin (r + 1) → I) (B : Fin (r + 1) → Finset (Fin n)),
  (∀ (i : Fin (r + 1)), (B i).card = w) →
    (∀ (i k : Fin (r + 1)), i ≠ k → Disjoint (B i) (B k)) →
      (∀ (i : Fin (r + 1)) (j : Fin n), Y (e i) j ≠ 0 ↔ j ∈ B i) → RhoFloor.Track89.rowHit r s Y → w ≤ s
@RhoFloor.Track89.erase_block : ∀ {I : Type} {r n s : ℕ} (Y : Matrix I (Fin n) RhoFloor.Track89.Bit)
  (e : Fin (r + 1) → I),
  (RhoFloor.Track89.rowErrors (Y (e (Fin.last r))) 0).card ≤ s →
    (∀ (i : I), Y i = 0 ∨ ∃ k, Y i = Y (e k)) → RhoFloor.Track89.rowHit r s Y
@RhoFloor.Track89.disjoint_design : ∀ {r n w : ℕ},
  r < n → (r + 1) * w ≤ n → ∃ Y, ∀ (s : ℕ), RhoFloor.Track89.rowHit r s Y ↔ w ≤ s
@RhoFloor.Track89.floor_design : ∀ {r n : ℕ}, r < n → ∃ Y, ∀ (s : ℕ), RhoFloor.Track89.rowHit r s Y ↔ n / (r + 1) ≤ s
@RhoFloor.Track89.universal_hit : ∀ {I : Type} {r n s : ℕ} (Y : Matrix I (Fin n) RhoFloor.Track89.Bit),
  r < n → (n - r) / 2 ≤ s → RhoFloor.Track89.rowHit (r + 1) s Y
@RhoFloor.Track89.rank_one_ceiling : ∀ {n s : ℕ},
  1 < n → ((∀ (Y : Matrix (Fin n) (Fin n) RhoFloor.Track89.Bit), RhoFloor.Track89.rowHit 1 s Y) ↔ n / 2 ≤ s)
@RhoFloor.Track89.identity_errors : ∀ {r n s : ℕ}, r < n → (RhoFloor.Track89.rowHit r s 1 ↔ 1 ≤ s)
@RhoFloor.Track89.oriented_product : ∀ {n r : ℕ}
  (L : RhoFloor.Track89.Input n r ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Input n r)
  (T : RhoFloor.Track89.Rect n n ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n) (x y : RhoFloor.Track89.Input n r),
  RhoFloor.Track89.oriented (RhoFloor.Track89.scrambled L T) (RhoFloor.Track89.leftSide L) x y = T ((L x).1 * (L y).2)
@RhoFloor.Track89.reject_linear : ∀ {n r : ℕ}
  (L : RhoFloor.Track89.Input n r ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Input n r)
  (T : RhoFloor.Track89.Rect n n ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n)
  (E : RhoFloor.Track89.Input n r →ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n),
  E ≠ 0 →
    have q := fun x => RhoFloor.Track89.scrambled L T x + E x;
    RhoFloor.Track89.polar q = RhoFloor.Track89.polar (RhoFloor.Track89.scrambled L T) ∧
      ∃ x, q x ≠ RhoFloor.Track89.oriented q (RhoFloor.Track89.leftSide L) x x
@RhoFloor.Track89.recognize : ∀ {n r : ℕ},
  0 < n →
    ∀ (q : RhoFloor.Track89.Input n r → RhoFloor.Track89.Rect n n)
      (T : RhoFloor.Track89.Rect n n ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n),
      (∃ P F, RhoFloor.Track89.verified q P F T) ↔ ∃ L, q = RhoFloor.Track89.scrambled L T
@RhoFloor.Track89.recover_word : ∀ {n r : ℕ},
  r < n →
    ∀ (q : RhoFloor.Track89.Input n r → RhoFloor.Track89.Rect n n)
      (P : RhoFloor.Track89.Input n r → RhoFloor.Track89.Input n r)
      (F : RhoFloor.Track89.Input n r →ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Input n r)
      (T : RhoFloor.Track89.Rect n n ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n),
      RhoFloor.Track89.verified q P F T → Matrix.rank (T.symm (T 1)) = n ∧ ∀ (x : RhoFloor.Track89.Input n r), q x ≠ T 1
@RhoFloor.Track89.recovered_basis : ∀ {n r : ℕ}
  (L : RhoFloor.Track89.Input n r ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Input n r)
  (T : RhoFloor.Track89.Rect n n ≃ₗ[RhoFloor.Track89.Bit] RhoFloor.Track89.Rect n n) (k : Fin r),
  have B := fun i j =>
    RhoFloor.Track89.polar (RhoFloor.Track89.scrambled L T) (L.symm (RhoFloor.Track89.probeU i k))
      (L.symm (RhoFloor.Track89.probeV k j));
  (∀ (i j : Fin n), B i j = T (Matrix.single i j 1)) ∧ ∑ i, B i i = T 1
@RhoFloor.Track89.deterministic_recovery : ∀ {n r : ℕ},
  r < n →
    ∀ (q : RhoFloor.Track89.Input n r → RhoFloor.Track89.Rect n n),
      (∃ L T, q = RhoFloor.Track89.scrambled L T) →
        ∀ (index : RhoFloor.Track89.Rect n n ≃ Fin (Fintype.card (RhoFloor.Track89.Rect n n))),
          ∃! y,
            y ∈ RhoFloor.Track89.chartWords q ∧
              (∀ z ∈ RhoFloor.Track89.chartWords q, index y ≤ index z) ∧ ∀ (x : RhoFloor.Track89.Input n r), q x ≠ y
RhoFloor.Track89.rectangle_gram : ∀ (mux : Bool),
  (RhoFloor.Track89.rectGram mux).PosSemidef ∧ (RhoFloor.Track89.rectGram mux).rank = 8
RhoFloor.Track89.rectangle_lifts : ∀ (mux : Bool) (i : Fin 3) (k : Fin 2) (l : Fin 10),
  ∀ p ∈ RhoFloor.Track89.rectRows mux i k,
    RhoFloor.Track89.integerEv (fun t => RhoFloor.Track89.tripleMoment mux (t ^^^ RhoFloor.Track89.tag ↑l)) p = 0
@RhoFloor.Track89.rectangle_obstruction : ∀ {W V : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  (G : RhoFloor.Track89.SpinGram W V) (mux : Bool) (a : Fin 3 → W) (x y z : Fin 2 → W),
  (∀ (i : Fin 3) (k : Fin 2),
      RhoFloor.Track89.matchedRows G mux (a i) (x k) (y k) (z k) ↑(RhoFloor.Track89.targetSign ↑i ↑k)) →
    False
RhoFloor.Track89.relabel_or : ∀ (f : ℕ → ℕ) (a b k : ℕ),
  RhoFloor.Track89.relabel f (a ||| b) k = RhoFloor.Track89.relabel f a k ||| RhoFloor.Track89.relabel f b k
RhoFloor.Track89.relabel_pow : ∀ (f : ℕ → ℕ) (i k : ℕ),
  RhoFloor.Track89.relabel f (2 ^ i) k = if i < k then 2 ^ f i else 0
RhoFloor.Track89.move_bound : ∀ (n i : ℕ), 4 ≤ n → i ≤ 32 → RhoFloor.Track89.moveFour n i ≤ 4 * n + n * n
RhoFloor.Track89.tag_move : ∀ (n i : ℕ),
  i ≤ 32 →
    RhoFloor.Track89.relabel (RhoFloor.Track89.embedFour n) (RhoFloor.Track89.tag i) 32 =
      RhoFloor.Track89.tag (RhoFloor.Track89.moveFour n i)
RhoFloor.Track89.restrict_four : ∀ (n : ℕ), 4 ≤ n → RhoFloor.Track89.passesTwo n → RhoFloor.Track89.passesTwo 4
RhoFloor.Track89.refute_larger : ∀ (n : ℕ), 4 ≤ n → ¬RhoFloor.Track89.passesTwo n
@RhoFloor.Track89.update_eval : ∀ {ι : Type} [inst : Fintype ι] (S : RhoFloor.Track73.Mat ι)
  (u v x y : RhoFloor.Track73.Vec ι) (a b c : ℚ),
  x ⬝ᵥ Matrix.mulVec (RhoFloor.Track89.updateForm S u v a b c) y =
    x ⬝ᵥ Matrix.mulVec S y + u ⬝ᵥ x * (a * u ⬝ᵥ y - c * v ⬝ᵥ y) + v ⬝ᵥ x * (b * v ⬝ᵥ y - c * u ⬝ᵥ y)
@RhoFloor.Track89.update_pos : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {S : RhoFloor.Track73.Mat ι}
  {u : RhoFloor.Track73.Vec ι},
  Matrix.PosDef S →
    ∀ {a b c : ℚ},
      0 < b →
        (c ^ 2 - a * b) * u ⬝ᵥ S⁻¹.mulVec u < b →
          ∀ (v : RhoFloor.Track73.Vec ι), Matrix.PosDef (RhoFloor.Track89.updateForm S u v a b c)
@RhoFloor.Track89.signing_step : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {S D : RhoFloor.Track73.Mat ι}
  {u v : RhoFloor.Track73.Vec ι},
  Matrix.PosDef S →
    Matrix.PosSemidef D →
      u ≠ 0 →
        v ≠ 0 →
          ∀ {q : ℚ},
            q = u ⬝ᵥ S⁻¹.mulVec u + RhoFloor.Track89.pinPrice * v ⬝ᵥ S⁻¹.mulVec v →
              have b := RhoFloor.Track89.tailPrice q;
              have a := RhoFloor.Track89.grid (RhoFloor.Track89.optimum b q);
              have T := fun s => RhoFloor.Track89.updateForm S u v a b (s * (2 * (RhoFloor.Track89.pinPrice + b)));
              (∀ (s : ℚ), s ^ 2 = 1 → Matrix.PosDef (T s)) ∧
                ∃ s, s ^ 2 = 1 ∧ RhoFloor.Track73.phi D (T s) ≤ RhoFloor.Track73.phi D S
@RhoFloor.Track89.price_signing : ∀ {ι J X : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (G : X → J → Bool)
  (z : X → RhoFloor.Track73.Vec ι) (u v : J → RhoFloor.Track73.Vec ι),
  (∀ (i : J), u i ≠ 0) →
    (∀ (i : J), v i ≠ 0) →
      (∀ (x : X) (i : J), (u i ⬝ᵥ z x) ^ 2 = 1) →
        (∀ (x : X) (i : J),
            have t := RhoFloor.Track73.sign (G x i) * u i ⬝ᵥ z x * v i ⬝ᵥ z x;
            t = 1 ∨ t = 3) →
          ∀ (L : Finset J) (S : RhoFloor.Track73.Mat ι),
            Matrix.PosDef S →
              (∀ (x : X),
                  have D := ∑ i ∈ L, RhoFloor.Track89.gateCost (u i) (v i);
                  z x ⬝ᵥ Matrix.mulVec S (z x) - z x ⬝ᵥ Matrix.mulVec D (z x) + 943 / 100 * RhoFloor.Track73.phi D S -
                      (2189 / 1000 - 1 / 10000) * ↑L.card <
                    0) →
                ∃ y, ∀ (x : X), ∃ i ∈ L, G x i ≠ y i
@RhoFloor.Track89.price_avoid : ∀ {ι J X : Type} [inst : Fintype ι] [DecidableEq ι] [inst_2 : Fintype J] [Nonempty ι]
  (G : X → J → Bool) (z : X → RhoFloor.Track73.Vec ι) (u v : J → RhoFloor.Track73.Vec ι),
  (∀ (i : J), u i ≠ 0) →
    (∀ (i : J), v i ≠ 0) →
      (∀ (x : X), z x ⬝ᵥ z x = ↑(Fintype.card ι)) →
        (∀ (x : X) (i : J), (u i ⬝ᵥ z x) ^ 2 = 1) →
          (∀ (x : X) (i : J),
              have t := RhoFloor.Track73.sign (G x i) * u i ⬝ᵥ z x * v i ⬝ᵥ z x;
              t = 1 ∨ t = 3) →
            4309 * Fintype.card ι ≤ 1000 * Fintype.card J → RhoFloor.Track73.Avoid G
@RhoFloor.Track89.signed_avoid : ∀ {J : Type} {m : ℕ} [inst : Fintype J] (a b c : J → Fin m) (p q t : J → Bool),
  4309 * (m + 1) ≤ 1000 * Fintype.card J →
    RhoFloor.Track73.Avoid fun x i => RhoFloor.Track89.signedGate (a i) (b i) (c i) (p i) (q i) (t i) x
@RhoFloor.Track89.mixed_avoid : ∀ {J : Type} {m : ℕ} {K : Type} [inst : Fintype J] [inst_1 : Fintype K]
  (a b c : J → Fin m) (p q t : J → Bool) (L : (Fin m → Bool) → K → Bool),
  1000 * m + 4309 * (m + 1) ≤ 1000 * (Fintype.card J + Fintype.card K) →
    RhoFloor.Track73.Avoid fun x =>
      Sum.elim (fun i => RhoFloor.Track89.signedGate (a i) (b i) (c i) (p i) (q i) (t i) x) (L x)
RhoFloor.Track89.six_inputs : ∀ (a b c : Fin 31 → Fin 6) (p q t : Fin 31 → Bool),
  RhoFloor.Track73.Avoid fun x i => RhoFloor.Track89.signedGate (a i) (b i) (c i) (p i) (q i) (t i) x
RhoFloor.Track89.simplex_pair : ∀ (a b : ℕ),
  a ≤ 21 →
    b ≤ 21 →
      RhoFloor.Track89.momentsThree (RhoFloor.Track89.tag a ||| RhoFloor.Track89.tag b) =
        ∑ k,
          ↑(RhoFloor.Track89.simplexWeight ↑k) / 18432 * ↑(RhoFloor.Track89.simplex a ↑k) *
            ↑(RhoFloor.Track89.simplex b ↑k)
RhoFloor.Track89.simplex_feasible : RhoFloor.Track89.wireRows 3 2 RhoFloor.Track89.momentsThree ∧
  RhoFloor.Track89.wirePSD 3 RhoFloor.Track89.momentsThree
RhoFloor.Track89.simplex_rank : (Matrix.of fun i j =>
      RhoFloor.Track89.momentsThree (RhoFloor.Track89.tag ↑i ||| RhoFloor.Track89.tag ↑j)).rank =
  11
RhoFloor.Track89.no_rank_only : RhoFloor.Track89.passesTwo 3 ∧ ¬RhoFloor.Track89.passesTwo 4
@RhoFloor.Track89.average_nonneg : ∀ {X : Type} [inst : Fintype X] (p f : X → ℝ),
  (∀ (x : X), 0 ≤ p x) → (∀ (x : X), 0 ≤ f x) → 0 ≤ RhoFloor.Track89.average p f
@RhoFloor.Track89.tensor_split : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] [inst_2 : DecidableEq I]
  (p : X → ℝ) (f : I → X → ℝ),
  (RhoFloor.Track89.average (RhoFloor.Track89.tensor p) fun x => ∏ i, f i (x i)) = ∏ i, RhoFloor.Track89.average p (f i)
@RhoFloor.Track89.tensor_one : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] [inst_2 : DecidableEq I]
  (p : X → ℝ), ∑ x, p x = 1 → ∑ x, RhoFloor.Track89.tensor p x = 1
@RhoFloor.Track89.tensor_eval : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] [inst_2 : DecidableEq I]
  (p f : X → ℝ),
  ∑ x, p x = 1 →
    ∀ (i : I), (RhoFloor.Track89.average (RhoFloor.Track89.tensor p) fun x => f (x i)) = RhoFloor.Track89.average p f
@RhoFloor.Track89.tensor_zero : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] [inst_2 : DecidableEq I]
  (p f g h : X → ℝ) (i j k : I),
  i ≠ j →
    i ≠ k →
      RhoFloor.Track89.average p f = 0 →
        (RhoFloor.Track89.average (RhoFloor.Track89.tensor p) fun x => f (x i) * g (x j) * h (x k)) = 0
@RhoFloor.Track89.probability_budget : ∀ {X : Type} [inst : Fintype X] (p f g : X → ℝ),
  (∀ (x : X), 0 ≤ p x) →
    ∑ x, p x = 1 →
      (∀ (x : X), f x ^ 2 = 1) →
        (∀ (x : X), g x ^ 2 = 1) →
          RhoFloor.Track89.average p f = 0 →
            ∀ (a b : ℝ),
              a ^ 2 = 1 →
                b ^ 2 = 1 → 0 ≤ 1 + a * RhoFloor.Track89.average p g + b * RhoFloor.Track89.average p fun x => f x * g x
@RhoFloor.Track89.affine_psd : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] (p : X → ℝ),
  (∀ (x : X), 0 ≤ p x) →
    ∀ (z : I → X → ℝ) (c : ℝ) (a : I → ℝ), 0 ≤ RhoFloor.Track89.average p fun x => (c + ∑ i, a i * z i x) ^ 2
@RhoFloor.Track89.move_vector : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : Module RhoFloor.Track89.Bit X]
  (S : Submodule RhoFloor.Track89.Bit X) (u v : X),
  u ∉ S →
    v ∉ S →
      ∃ e,
        e u = v ∧ (∀ z ∈ S, e z = z) ∧ ∀ (f : Module.Dual RhoFloor.Track89.Bit X), f u = f v → ∀ (z : X), f (e z) = f z
@RhoFloor.Track89.match_frame : ∀ {I J X : Type} [inst : AddCommGroup X] [inst_1 : Module RhoFloor.Track89.Bit X]
  [Fintype J] (A : I → Module.Dual RhoFloor.Track89.Bit X) (B C : J → X),
  LinearIndependent RhoFloor.Track89.Bit B →
    LinearIndependent RhoFloor.Track89.Bit C →
      (∀ (i : I) (j : J), (A i) (B j) = (A i) (C j)) →
        ∃ e, (∀ (j : J), e (B j) = C j) ∧ ∀ (i : I) (x : X), (A i) (e x) = (A i) x
@RhoFloor.Track89.paired_frames : ∀ {I J X : Type} [inst : AddCommGroup X] [inst_1 : Module RhoFloor.Track89.Bit X]
  [Fintype I] [Fintype J] [FiniteDimensional RhoFloor.Track89.Bit X] (A C : I → Module.Dual RhoFloor.Track89.Bit X)
  (B D : J → X),
  LinearIndependent RhoFloor.Track89.Bit A →
    LinearIndependent RhoFloor.Track89.Bit B →
      LinearIndependent RhoFloor.Track89.Bit C →
        LinearIndependent RhoFloor.Track89.Bit D →
          (∀ (i : I) (j : J), (A i) (B j) = (C i) (D j)) →
            ∃ e, (∀ (j : J), e (B j) = D j) ∧ ∀ (i : I) (x : X), (C i) (e x) = (A i) x
@RhoFloor.Track89.gray_flag : ∀ {A B : Type} (R : A → B → Prop) (P : Finset (A × B)),
  RhoFloor.Track89.noFour R →
    (∀ e ∈ P, R e.1 e.2) →
      P.card ≤ 4 →
        ∀ (x : A) (y : B), RhoFloor.Track89.gray R P x y → RhoFloor.Track89.flagL R P x = RhoFloor.Track89.flagR R P y
@RhoFloor.Track89.positive_flag : ∀ {A B : Type} (R : A → B → Prop) (P : Finset (A × B)),
  RhoFloor.Track89.noFour R →
    ∀ (x : A) (y : B), (x, y) ∈ P → R x y → RhoFloor.Track89.flagL R P x ≠ RhoFloor.Track89.flagR R P y
RhoFloor.Track89.color_dot : ∀ (i j : Fin 3),
  RhoFloor.Track89.dotTwo (RhoFloor.Track89.encodeL i) (RhoFloor.Track89.encodeR j) = if i = j then 0 else 1
@RhoFloor.Track89.twin_four : ∀ {A B : Type} (R : A → B → Prop) (P : Finset (A × B)),
  RhoFloor.Track89.noFour R → (∀ e ∈ P, R e.1 e.2) → P.card ≤ 4 → RhoFloor.Track89.twinHit R P
```
