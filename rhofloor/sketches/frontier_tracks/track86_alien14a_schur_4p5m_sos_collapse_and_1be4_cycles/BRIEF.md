# Track 86 · Schur signing, local moments and cycle packings

Import `RhoFloor.Frontier.Track86`. The public theorem `RhoFloor.Track86.track86_master_capstone` is the conjunction of 107 component types. Its proof consists of those constants in the same order. This brief uses $m$ input bits, $N$ output bits and $z_i=(-1)^{x_i}$. `Avoid G` means that some output is missed by every input.

## What the bounds cover

For any finite rational matrix dimension and $S\succ0$, `polarized` converts $B\succeq0$, $E=E^\top$, $B\pm E\succeq0$ into `Major B E`. For $q=\mathrm{tr}(S^{-1}B)$, $0\le c<1$ and $(1-c^2)q\le c$, `schur_drop` proves both positive definite updates, the exact inverse-average identity and domination by $S^{-1}$. `direct_drop` gives the drop $q$ against any positive semidefinite remaining sum. `aggregate_pass` and `one_pass` prove $\sum q_i\le d/u$ and avoidance for the explicit rational `sweep` on any complete duplicate-free order, with their stated charge and budget hypotheses. Given the initial matrix total, `stream_eq` proves that a running update reproduces this sweep using only the current block. The gate corollaries express existence. They use the signing pass on the selected spectral gates, with separate classification, subset selection or affine reductions where needed. This is a mathematical algorithm, with no machine runtime or bit-complexity theorem.

| Component | Admissible coordinates | Sufficient count |
|---|---|---|
| `pure03fc` | Signed pin XOR AND of two signed literals | $2N\ge9(m+1)$ |
| `pure01fe` | Any mixture of two or three tails | $N\ge8(m+1)$ |
| `and4_pin` | Four tails | $N\ge12(m+1)$ |
| `and5_pin` | Five tails ($\mathrm{AND}_5\oplus x_6$) | $N\ge18(m+1)$ |
| `all_nc03` | Track 66 `NC03`, arbitrary ternary truth tables over the two-element field | $2N\ge15m+7$ |
| `aik06` | Two or three tails or Track 73 `UAC` | $N\ge9m+8$ |
| `kernel_avoid` | Two tails on the fibre $Lx=L0$ | $2N_Q\ge9(m_{\rm eff}+1)$ |
| `coupled_avoid` | Arbitrary Boolean block $L$ and two-tail block $G$ | $2(N_L+N_Q)\ge11m+9$ |

`Pinned` allows constants, negations and repeated wires. Packed table labels use the flips in `truth_tables`. The size inequalities allow $m=0$. In the `NC03` encoding a nonempty output supplies a map from three slots to input indices, so that case is vacuous. `UAC` requires a choice of output whose fibre on each nonempty affine flat lies in a proper subflat. The effective size counts distinct nonzero coordinate functions on the chosen fibre. `kernel_tests` states the exact generator hypothesis needed for testing them. For affine $L$ a basis of the homogeneous kernel suffices.

The unsigned twin construction covers every word of weight at most two and every pattern on at most three coordinates for any injective incidence list. The order-four cyclic plane gives $m=189,N=210$, no four-cycle, a six-cycle and twin XOR bias $1/4$. `plane_counts` gives the general size identity conditional on the plane parameters. The verifier independently checks the field model of order four.

## Moment witnesses and cycle hypotheses

* `Gold.goldreich_pd` handles any finite indexed family of ordered injections of five base variables. Edges may overlap or repeat. It proves all nine equalities per edge for arbitrary three targets, unit diagonal and strict positive definiteness with pivot bound $1/4$, attained when an edge exists.
* `UV.valiant_pd` handles $n\ge1,r\ge3$, arbitrary leaf targets and arbitrary $r-2$ triples of distinct nodes **within each cell** with any targets. It proves the true product-law Gram identity, all $3n^2r+3n^2(r-2)$ equations, unit diagonal, strict positive definiteness and attained pivot minimum $1/6$. Leaf equations hold pointwise. Tree triples are constrained in moments.
* `full_quad`, `full_xor` and `sos_barrier` rule out an identity equating $-1$ on the Boolean cube to a finite sum of squares of real affine forms plus arbitrary real degree-at-most-two polynomials vanishing on the indicated individual gate fibres. The homogeneous coordinate is fixed to spin $+1$. The witnesses supply the matrix hypotheses of this general theorem.
* `planes_census` finds 16 of 18 uniform pair planes. The other two have ten-point weighted duals. `bipartite_barrier` assumes the identified pair has the prescribed flip and the other slots and pair represent three distinct independent classes. It excludes signed degree-at-most-two certificates under that hypothesis. `matched_bijection` gives the exact XOR shear with fixed packed-table flips.
* `exact_seven` characterizes the seven positive pair offsets $1+z_i z_j$ with distinct slots in the stored representatives. `odd_cycles` and `packed_mux` use $m>0$, odd $\ell\ge3$ and $T\ge(4\ell-1)m$ cycles. The latter needs an injection of gate occurrences into the output. `cycle_sweep` allows edge-specific signs in arbitrary order and already works for $36T>(50\ell+200)m$. `shared_rates` and `shared_cycles` also give a common bit per cycle at $11m,19m,27m$ for lengths $3,5,7$. `triangles069f` and `packed_triangles` use one bit per triangle and $2T\ge9(m+1)$.

## Corrections to the numerical and structural claims

The sharp scalar constant-leverage two-endpoint value is $4$ for width three. The greedy scalar budget permits every sorted leverage multiset. These statements do not identify a global minimizer for the varying-leverage envelope or prove that every such list comes from matrices. The shared-pin table `0x7888` is bent and has a quadratic threshold of weight nine. Independent distinct $U$ spins have moment $1/9$, which prevents a universal denominator of twelve. Bipartiteness alone does not imply the three-class condition. The proof guide details the precise scope of each correction.

## Complete component types

The following is the unedited output of `#check @RhoFloor.Track86.<name>` in capstone order, with `RhoFloor.Track86` open. The reproduction commands are in `TRACK86_LEAN_STATUS.md`.

```text
plane_intersection : ∀ (x y : Fin 21),
  x ≠ y → ∃ i j, line4 (x, i) = line4 (y, j) ∧ ∀ (k l : Fin 5), line4 (x, k) = line4 (y, l) → k = i ∧ l = j
order_four_cover : (∀ (y : RhoFloor.Track73.Cube (Bool × Fin 21 × Fin 5)),
    {j | y j = true}.card ≤ 2 → ∃ u v p, twins Prod.fst line4 u v p = y) ∧
  ∀ (S : Finset (Bool × Fin 21 × Fin 5)),
    S.card ≤ 3 →
      ∀ (y : RhoFloor.Track73.Cube (Bool × Fin 21 × Fin 5)), ∃ u v p, ∀ j ∈ S, twins Prod.fst line4 u v p j = y j
@kernel_tests : ∀ {I K M : Type} (L : RhoFloor.Track73.Cube I → RhoFloor.Track73.Cube K)
  (v : M → RhoFloor.Track73.Cube I),
  (∀ (j : M), L (v j) = L fun x => false) →
    (∀ (f : RhoFloor.Track73.Cube I → Bool),
        (f fun x => false) = false →
          (∀ (x y : RhoFloor.Track73.Cube I), (f fun i => x i ^^ y i) = (f x ^^ f y)) →
            (∀ (j : M), f (v j) = false) → ∀ (x : RhoFloor.Track73.Cube I), (L x = L fun x => false) → f x = false) →
      ∀ (a b : I),
        ((column L a = fun x => false) ↔ ∀ (j : M), v j a = false) ∧
          (column L a = column L b ↔ ∀ (j : M), v j a = v j b)
@packed_mux : ∀ {I J N : Type} [inst : Fintype I] [inst_1 : Fintype J] {l : ℕ} (s b d : J × Fin l → I),
  Odd l →
    3 ≤ l →
      0 < Fintype.card I →
        (4 * l - 1) * Fintype.card I ≤ Fintype.card J →
          ∀ (G : RhoFloor.Track73.Cube I → RhoFloor.Track73.Cube N) (w : J × Fin l ↪ N),
            (∀ (x : RhoFloor.Track73.Cube I) (i : J × Fin l), G x (w i) = cycleMap s b d x i) → RhoFloor.Track73.Avoid G
@packed_triangles : ∀ {I J N : Type} [inst : Fintype I] [inst_1 : Fintype J] (p q : J → Fin 3 → I) (a b c : J → I),
  9 * (Fintype.card I + 1) ≤ 2 * Fintype.card J →
    ∀ (G : RhoFloor.Track73.Cube I → RhoFloor.Track73.Cube N) (w : J × Fin 3 ↪ N),
      (∀ (x : RhoFloor.Track73.Cube I) (j : J) (k : Fin 3), G x (w (j, k)) = triMap p q a b c x j k) →
        RhoFloor.Track73.Avoid G
planes_census : zeroCore.length = 18 ∧
  (List.filter planeOK zeroCore).length = 16 ∧
    List.map RhoFloor.Track81.Record.t (List.filter (fun r => !planeOK r) zeroCore) = [5761, 6625] ∧
      (zeroCore.all fun r => RhoFloor.Track81.dualOK r && (planeOK r || tenOK r && !hasPlane r.t)) = true ∧
        List.map RhoFloor.Track81.Record.t (List.filter planeOK zeroCore) =
          [1683, 1687, 1695, 5763, 5767, 5783, 5784, 5785, 5786, 5787, 5790, 6375, 6627, 6630, 7140, 7905]
plane_xor : ∀ r ∈ List.filter planeOK zeroCore,
  ∀ (s u w : Bool), restricted r.t s u w = (restricted r.t false false false ^^ s ^^ u ^^ w)
mux_table : ∀ (s u v w : Bool),
  RhoFloor.Track73.Atlas.table 7140 ![s, u, v, w] = ((if s = true then v else u) ^^ w) ∧
    RhoFloor.Track73.Atlas.table 7140 ![s, u, v, w] = RhoFloor.Track73.Atlas.table 7905 ![!s, !(u ^^ v), u, w]
@matched_bijection : ∀ {K : Type} (s u v : RhoFloor.Track73.Cube K),
  shear u (shear u v) = v ∧
    ∀ (a k d : K),
      RhoFloor.Track73.Atlas.table 7140 ![s a, u k, v k, u d] =
        RhoFloor.Track73.Atlas.table 7905 ![!s a, !shear u v k, u k, u d]
truth_tables : ∀ (a b c d : Bool),
  RhoFloor.Track73.Atlas.table 1020 ![a, !b, !c, d] = !(b && c ^^ d) ∧
    RhoFloor.Track73.Atlas.table 510 ![!a, !b, !c, d] = !(a && b && c ^^ d) ∧
      RhoFloor.Track73.Atlas.table 15555 ![a, b, c, d] = !(b ^^ c ^^ d) ∧
        RhoFloor.Track73.Atlas.table 7905 ![!a, !b, c, d] = (a && b ^^ c ^^ d) ∧
          RhoFloor.Track73.Atlas.table 1785 ![a, b, !c, d] = !((a ^^ b) && c ^^ d) ∧
            ∀ (p : Bool), (a && b ^^ p ^^ (c && d ^^ p)) = RhoFloor.Track73.Atlas.table 30856 ![a, b, c, d]
ejection : List.map (fun r => (r.t, r.tier)) (List.filter (fun r => [1785, 7905].contains r.t) RhoFloor.Track81.core) =
    [(1785, 1), (7905, 0)] ∧
  RhoFloor.Track73.Atlas.bent 30856 = true ∧
    (RhoFloor.Track73.Atlas.points.all fun m =>
        (RhoFloor.Track81.moment RhoFloor.Track73.Atlas.points (30856 ^^^ RhoFloor.Track73.Atlas.character m)).natAbs ==
          4) =
      true
hard_substitution : ∀ (t : ℕ), t = 1785 ∨ t = 7905 → ¬RhoFloor.Track73.DegreeTwo (RhoFloor.Track73.Atlas.table t)
@effective_size : ∀ {I K : Type} [inst : Fintype I] [inst_1 : Fintype K]
  (L : RhoFloor.Track73.Cube I → RhoFloor.Track73.Cube K), (live L).card ≤ Fintype.card I
@equal_rows : ∀ {I K : Type} (L : RhoFloor.Track73.Cube I → RhoFloor.Track73.Cube K) (i j : I),
  ((column L i = fun x => false) ↔ ∀ (x : RhoFloor.Track73.Cube I), (L x = L fun x => false) → x i = false) ∧
    (column L i = column L j ↔ ∀ (x : RhoFloor.Track73.Cube I), (L x = L fun x => false) → x i = x j)
@kernel_projection : ∀ {I K : Type} [inst : Fintype I] [inst_1 : Fintype K]
  (L : RhoFloor.Track73.Cube I → RhoFloor.Track73.Cube K),
  ∃ w, ∀ (x : RhoFloor.Track73.Cube I), (L x = L fun x => false) → ∃ z, ∀ (i : I), (w i).elim false z = x i
@pinned_rewire : ∀ {I K : Type} (w : I → Option K) {f : RhoFloor.Track73.Cube I → Bool},
  Pinned 2 f → Pinned 2 fun z => f fun i => (w i).elim false z
@kernel_avoid : ∀ {I K J : Type} [inst : Fintype I] [inst_1 : Fintype K] [inst_2 : Fintype J]
  (L : RhoFloor.Track73.Cube I → RhoFloor.Track73.Cube K) (G : RhoFloor.Track73.Cube I → RhoFloor.Track73.Cube J),
  (∀ (i : J), Pinned 2 fun x => G x i) →
    9 * ((live L).card + 1) ≤ 2 * Fintype.card J →
      ∃ y, ∀ (x : RhoFloor.Track73.Cube I), (L x = L fun x => false) → G x ≠ y
@coupled_avoid : ∀ {I K J : Type} [inst : Fintype I] [inst_1 : Fintype K] [inst_2 : Fintype J]
  (L : RhoFloor.Track73.Cube I → RhoFloor.Track73.Cube K) (G : RhoFloor.Track73.Cube I → RhoFloor.Track73.Cube J),
  (∀ (i : J), Pinned 2 fun x => G x i) →
    11 * Fintype.card I + 9 ≤ 2 * (Fintype.card K + Fintype.card J) → RhoFloor.Track73.Avoid fun x => (L x, G x)
@total_reward : ∀ {I J : Type} [inst : Fintype J] {l : ℕ} (b : J × Fin l → I),
  Odd l →
    ∀ (x : RhoFloor.Track73.Cube I),
      ↑(Fintype.card J) ≤
        ∑ e, (reward x (b e) (b (nextEdge e)) - stepSize l * (1 / 2 + reward x (b e) (b (nextEdge e))))
@cycle_sweep : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] {l : ℕ} [inst_2 : DecidableEq I]
  [inst_3 : DecidableEq J] (s b d : J × Fin l → I),
  Odd l →
    ∀ (order : List (J × Fin l)),
      order.Nodup →
        (∀ (e : J × Fin l), e ∈ order) →
          0 < Fintype.card I →
            (50 * l + 200) * Fintype.card I < 36 * Fintype.card J →
              have u := stepSize l * 9 / 10;
              have U := fun e => RhoFloor.Track73.unitV (d e);
              have V := fun e => RhoFloor.Track73.unitV (b e) + RhoFloor.Track73.unitV (b (nextEdge e));
              have B := fun e => dom 1 (U e) (V e);
              have E := fun e => cross (U e) (V e);
              have m := ↑(Fintype.card I);
              have ε := (↑(Fintype.card J) - 5 / 2 * (m / u)) / (u * (m + 1));
              have t := sweep B E (m / u) order (u • (ε • 1 + (List.map B order).sum));
              t.2.1 ≤ m / u ∧ ∀ (x : RhoFloor.Track73.Cube I), cycleMap s b d x ≠ t.1
@odd_cycles : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] {l : ℕ} (s b d : J × Fin l → I),
  Odd l →
    3 ≤ l → 0 < Fintype.card I → (4 * l - 1) * Fintype.card I ≤ Fintype.card J → RhoFloor.Track73.Avoid (cycleMap s b d)
cycle_constants : 4 * 3 - 1 = 11 ∧ 4 * 5 - 1 = 19 ∧ 4 * 7 - 1 = 27 ∧ 11 * 3 = 33 ∧ 19 * 5 = 95 ∧ 27 * 7 = 189
@restriction : ∀ {I K : Type} {g : I → K} {c : RhoFloor.Track73.Cube I} {r : RhoFloor.Track81.Record} {a p q d : I},
  Bipartite g c r a p q d →
    ∀ (z : RhoFloor.Track73.Cube K),
      have x := colour g c z;
      wired r a p q d x = (restricted r.t false false false ^^ x a ^^ x p ^^ x d)
@annihilate : ∀ {I K : Type} [inst : Fintype K] [inst_1 : DecidableEq K] {g : I → K} {c : RhoFloor.Track73.Cube I}
  {r : RhoFloor.Track81.Record} {a p q d : I},
  Bipartite g c r a p q d →
    ∀ (y : Bool) {Q : RhoFloor.Track73.Cube I → ℚ},
      RhoFloor.Track81.Degree 2 Q →
        ∑ z, RhoFloor.Track73.sign (wired r a p q d (colour g c z) ^^ y) * Q (colour g c z) = 0
@bipartite_barrier : ∀ {I K J : Type} [inst : Fintype K] [inst_1 : DecidableEq K] [inst_2 : Fintype J] (g : I → K)
  (c : RhoFloor.Track73.Cube I) (r : J → RhoFloor.Track81.Record) (a p q d : J → I),
  (∀ (j : J), Bipartite g c (r j) (a j) (p j) (q j) (d j)) →
    ∀ (y : RhoFloor.Track73.Cube J) (Q : J → RhoFloor.Track73.Cube I → ℚ),
      (∀ (j : J), RhoFloor.Track81.Degree 2 (Q j)) →
        have F := fun x => ∑ j, RhoFloor.Track73.sign (wired (r j) (a j) (p j) (q j) (d j) x ^^ y j) * Q j x;
        ∑ z, F (colour g c z) = 0 ∧ ¬∀ (x : RhoFloor.Track73.Cube I), 1 ≤ F x
@cross_rank : ∀ {I K : Type} [inst : Fintype I] [inst_1 : Fintype K] (u v : K → RhoFloor.Track73.Vec I),
  Matrix.rank (∑ i, cross (u i) (v i)) ≤ 2 * Fintype.card K
@cycle_major : ∀ {I K : Type} [inst : Fintype I] [inst_1 : Fintype K] {a : ℚ},
  0 < a → ∀ (u v : K → RhoFloor.Track73.Vec I), RhoFloor.Track73.Major (∑ i, dom a (u i) (v i)) (∑ i, cross (u i) (v i))
mux_identity : ∀ (s b c d : Bool),
  RhoFloor.Track73.sign (mux s b c d) *
        (RhoFloor.Track73.sign d * (RhoFloor.Track73.sign b + RhoFloor.Track73.sign c)) =
      1 + RhoFloor.Track73.sign b * RhoFloor.Track73.sign c ∧
    (RhoFloor.Track73.sign b + RhoFloor.Track73.sign c) ^ 2 =
      2 * (1 + RhoFloor.Track73.sign b * RhoFloor.Track73.sign c)
@odd_reward : ∀ {I K : Type} [inst : Fintype K] (b : K → I) (p : Equiv.Perm K),
  Odd (Fintype.card K) →
    ∀ (x : RhoFloor.Track73.Cube I),
      2 ≤ ∑ i, reward x (b i) (b (p i)) ∧ ∑ i, reward x (b i) (b (p i)) ≤ 2 * ↑(Fintype.card K)
@spin_norm : ∀ {I : Type} [inst : Fintype I] (x : RhoFloor.Track73.Cube I), spin x ⬝ᵥ spin x = ↑(Fintype.card I)
@edge_eval : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (a : ℚ) (s b c d : I)
  (x : RhoFloor.Track73.Cube I),
  have u := RhoFloor.Track73.unitV d;
  have v := RhoFloor.Track73.unitV b + RhoFloor.Track73.unitV c;
  spin x ⬝ᵥ Matrix.mulVec (dom a u v) (spin x) = a / 2 + reward x b c / a ∧
    RhoFloor.Track73.sign (mux (x s) (x b) (x c) (x d)) * spin x ⬝ᵥ Matrix.mulVec (cross u v) (spin x) = reward x b c
@edge_valid : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (u P : ℚ),
  0 < u →
    1 ≤ P * u →
      ∀ (s b c d : I) (x : RhoFloor.Track73.Cube I),
        Charge { u := u * 9 / 10, m := 5 / 2, h := reward x b c - u * (1 / 2 + reward x b c) } P
          (dom 1 (RhoFloor.Track73.unitV d) (RhoFloor.Track73.unitV b + RhoFloor.Track73.unitV c))
          (cross (RhoFloor.Track73.unitV d) (RhoFloor.Track73.unitV b + RhoFloor.Track73.unitV c)) (spin x)
          (mux (x s) (x b) (x c) (x d))
spin_xor : ∀ (u v : Bool), RhoFloor.Track73.sign (u ^^ v) = RhoFloor.Track73.sign u * RhoFloor.Track73.sign v
@lift_norm : ∀ {I : Type} [inst : Fintype I] (x : RhoFloor.Track73.Cube I),
  RhoFloor.Track73.liftSign x ⬝ᵥ RhoFloor.Track73.liftSign x = ↑(Fintype.card (Option I))
@pinned_signal : ∀ {I : Type} [inst : Fintype I] {k : ℕ},
  1 ≤ k → ∀ {f : RhoFloor.Track73.Cube I → Bool}, Pinned k f → GateSignal f (2 * ↑k - 1)
@signal3 : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (G : RhoFloor.Track73.Cube I → J → Bool),
  (∀ (i : J), GateSignal (fun x => G x i) 3) → 9 * (Fintype.card I + 1) ≤ 2 * Fintype.card J → RhoFloor.Track73.Avoid G
@pure03fc : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (G : RhoFloor.Track73.Cube I → J → Bool),
  (∀ (i : J), Pinned 2 fun x => G x i) → 9 * (Fintype.card I + 1) ≤ 2 * Fintype.card J → RhoFloor.Track73.Avoid G
@pure01fe : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (G : RhoFloor.Track73.Cube I → J → Bool),
  (∀ (i : J), (Pinned 2 fun x => G x i) ∨ Pinned 3 fun x => G x i) →
    8 * (Fintype.card I + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@and4_pin : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (G : RhoFloor.Track73.Cube I → J → Bool),
  (∀ (i : J), Pinned 4 fun x => G x i) → 12 * (Fintype.card I + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@and5_pin : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (G : RhoFloor.Track73.Cube I → J → Bool),
  (∀ (i : J), Pinned 5 fun x => G x i) → 18 * (Fintype.card I + 1) ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@aik06 : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (G : RhoFloor.Track73.Cube I → J → Bool),
  (∀ (i : J), (RhoFloor.Track73.UAC fun x => G x i) ∨ (Pinned 2 fun x => G x i) ∨ Pinned 3 fun x => G x i) →
    9 * Fintype.card I + 8 ≤ Fintype.card J → RhoFloor.Track73.Avoid G
@Gold.goldreich_pd : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (edge : J → Fin 5 ↪ I)
  (y s : J → Bool) [inst_2 : Fintype I] [inst_3 : Fintype J] (t : J → Bool),
  have X := ldl (Gold.row edge y s) Gold.pivot;
  UnitLower (Gold.row edge y s) Gold.stage ∧
    Matrix.PosDef X ∧
      (∀ (i : Gold.Index I J), 1 / 4 ≤ Gold.pivot i ∧ X i i = 1) ∧
        ∀ (j : J),
          Gold.pivot (Gold.left j) = 1 / 4 ∧
            quadEq X none (Gold.base ((edge j) 3)) (Gold.base ((edge j) 4)) (Gold.left j) (y j) ∧
              xorEq X none (Gold.base ((edge j) 0)) (Gold.left j) (Gold.right j) (s j) ∧
                xorEq X none (Gold.base ((edge j) 1)) (Gold.base ((edge j) 2)) (Gold.right j) (t j)
@ldl_pd : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (l : I → RhoFloor.Track73.Vec I)
  (d : RhoFloor.Track73.Vec I) (level : I → ℕ), UnitLower l level → (∀ (i : I), 0 < d i) → Matrix.PosDef (ldl l d)
@ldl_entry : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (l : I → RhoFloor.Track73.Vec I)
  (d : RhoFloor.Track73.Vec I) (i j : I), ldl l d i j = l i ⬝ᵥ (Matrix.diagonal d).mulVec (l j)
@ldl_single : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (d v : RhoFloor.Track73.Vec I) (i : I) (c : ℚ),
  Pi.single i c ⬝ᵥ (Matrix.diagonal d).mulVec v = c * (d i * v i)
@full_quad : ∀ {I : Type} (o a b c : I) (p : Fin 7 → ℝ) {X : RhoFloor.Track73.Mat I} {y : Bool},
  quadEq X o a b c y → X o o = 1 → (Vanishes p fun u v => u && v ^^ y) → (localLift o a b c p) X = 0
@full_xor : ∀ {I : Type} (o a b c : I) (p : Fin 7 → ℝ) {X : RhoFloor.Track73.Mat I} {y : Bool},
  xorEq X o a b c y →
    X o o = 1 → Matrix.IsHermitian X → (Vanishes p fun u v => u ^^ v ^^ y) → (localLift o a b c p) X = 0
@localLift_eval : ∀ {I : Type} (o a b c : I) (p : Fin 7 → ℝ) (x : RhoFloor.Track73.Cube I),
  x o = false →
    have u := ↑(RhoFloor.Track73.sign (x a));
    have v := ↑(RhoFloor.Track73.sign (x b));
    have w := ↑(RhoFloor.Track73.sign (x c));
    (localLift o a b c p) (Matrix.vecMulVec (spin x) (spin x)) = localForm p u v w (u * v) (u * w) (v * w)
scalar_schur : ∀ (q c : ℚ),
  0 < q → 0 ≤ c → 0 < 1 + c * q - q → ((1 / (1 + c * q - q) + 1 / (1 + c * q + q)) / 2 ≤ 1 ↔ (1 - c ^ 2) * q ≤ c)
@constant_ceiling : ∀ {a u c : ℝ},
  0 < a →
    0 < u →
      0 < c → (u + c) * (a / 2 + 1 / (2 * a)) ≤ 1 → (u + c) * (a / 2 + 9 / (2 * a)) ≤ 3 → 4 ≤ (1 - c ^ 2) / (u * c)
constant_equality : have a := √3;
have u := a / 6;
have c := a / 3;
0 < a ∧
  0 < u ∧
    0 < c ∧
      c < 1 ∧ (u + c) * (a / 2 + 1 / (2 * a)) = 1 ∧ (u + c) * (a / 2 + 9 / (2 * a)) = 3 ∧ (1 - c ^ 2) / (u * c) = 4
greedy_tail : ∀ (q : ℚ) (s : List ℚ), (∀ a ∈ s, q ≤ a) → q ≤ (q + s.sum) / (↑s.length + 1)
bent_threshold : RhoFloor.Track73.PTF 9 (RhoFloor.Track73.Atlas.table 30856)
entry_denominator : 1 / 9 = -1 / 3 * (-1 / 3) ∧ ¬∃ k, 1 / 9 = ↑k / 12
sorted_cap : ∀ (P : ℚ) (s : List ℚ),
  (∀ q ∈ s, 0 ≤ q) → s.sum ≤ P → List.Pairwise (fun x1 x2 => x1 ≤ x2) s → GreedyCap P s
greedy_cost : ∀ (P : ℚ) (g : ℚ → ℚ) (s : List ℚ),
  (∀ q ∈ s, 0 ≤ q) ∧ s.sum ≤ P ↔ ∃ t, t.Perm s ∧ GreedyCap P t ∧ (List.map g t).sum = (List.map g s).sum
@all_nc03 : ∀ {m N : ℕ} (G : RhoFloor.Track60.Printer m N),
  RhoFloor.Track66.NC03 G → 15 * m + 7 ≤ 2 * N → RhoFloor.Track73.Avoid G
no_offset : ∀ (t : ℕ), separates t = true → ¬PairOffset t
exact_seven : List.map RhoFloor.Track81.Record.t (List.filter (fun r => seven.contains r.t) zeroCore) = seven ∧
  ∀ r ∈ zeroCore, PairOffset r.t ↔ r.t ∈ seven
@pair_eval : ∀ {ι : Type} [inst : Fintype ι] (a : ℚ) (u v x : RhoFloor.Track73.Vec ι),
  x ⬝ᵥ Matrix.mulVec (dom a u v) x = a / 2 * (u ⬝ᵥ x) ^ 2 + (v ⬝ᵥ x) ^ 2 / (2 * a) ∧
    x ⬝ᵥ Matrix.mulVec (cross u v) x = u ⬝ᵥ x * v ⬝ᵥ x
@pair_major : ∀ {ι : Type} [inst : Fintype ι] {a : ℚ},
  0 < a → ∀ (u v : RhoFloor.Track73.Vec ι), RhoFloor.Track73.Major (dom a u v) (cross u v)
@convex_pair : ∀ {w : Rate} {a T t : ℚ}, Covers w a T → 1 ≤ t → t ≤ T → Envelope w (energyAt a t) t
@signals : ∀ {ι X J : Type} [inst : Fintype ι] [inst_1 : Fintype J] (z : X → RhoFloor.Track73.Vec ι),
  (∀ (x : X), z x ⬝ᵥ z x = ↑(Fintype.card ι)) →
    ∀ (G : X → J → Bool → Prop) (w : Rate),
      0 < w.u →
        0 ≤ w.m →
          w.m * (↑(Fintype.card ι) / w.u) < ↑(Fintype.card J) * w.h →
            (∀ (i : J), ∃ a T, Covers w a T ∧ Signal z (fun x => G x i) T) → ∃ y, ∀ (x : X), ¬∀ (i : J), G x i (y i)
covers3 : Covers rate3 (9 / 5) 3
covers4 : Covers rate4 (127 / 50) 5
covers_mix : Covers rate4 (9 / 5) 3
covers5 : Covers rate5 (81 / 25) 7
covers6 : Covers rate6 (39 / 10) 9
@budget3 : ∀ {m n : ℕ}, 9 * (m + 1) ≤ 2 * n → rate3.m * (↑(m + 1) / rate3.u) < ↑n * rate3.h
@sweep_bound : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq J]
  (B E : J → RhoFloor.Track73.Mat ι) (w : Rate) (P : ℚ) (fee : J → ℚ),
  (∀ (i : J), RhoFloor.Track73.Major (B i) (E i)) →
    ∀ (l : List J),
      l.Nodup →
        ∀ (S : RhoFloor.Track73.Mat ι),
          Matrix.PosDef S →
            RhoFloor.Track73.phi (List.map B l).sum S ≤ P →
              have t := sweep B E P l S;
              Matrix.PosDef t.2.2 ∧
                t.2.1 ≤ RhoFloor.Track73.phi (List.map B l).sum S ∧
                  ∀ (v : RhoFloor.Track73.Vec ι),
                    (∀ i ∈ l, Charge { u := w.u, m := w.m, h := fee i } P (B i) (E i) v (t.1 i)) →
                      v ⬝ᵥ Matrix.mulVec t.2.2 v ≤
                        v ⬝ᵥ Matrix.mulVec S v - w.u * v ⬝ᵥ Matrix.mulVec (List.map B l).sum v + w.m * t.2.1 -
                          (List.map fee l).sum
@aggregate_pass : ∀ {ι J X : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq J]
  (B E : J → RhoFloor.Track73.Mat ι) (w : Rate) [inst_3 : Fintype J] (fee : X → J → ℚ) (credit : ℚ),
  (∀ (x : X), credit ≤ ∑ i, fee x i) →
    (∀ (i : J), RhoFloor.Track73.Major (B i) (E i)) →
      ∀ (l : List J),
        l.Nodup →
          (∀ (i : J), i ∈ l) →
            0 < w.u →
              0 ≤ w.m →
                w.m * (↑(Fintype.card ι) / w.u) < credit →
                  ∀ (v : X → RhoFloor.Track73.Vec ι),
                    (∀ (x : X), v x ⬝ᵥ v x = ↑(Fintype.card ι)) →
                      ∀ (G : X → J → Bool → Prop),
                        (∀ (x : X) (i : J) (b : Bool),
                            G x i b →
                              Charge { u := w.u, m := w.m, h := fee x i } (↑(Fintype.card ι) / w.u) (B i) (E i) (v x)
                                b) →
                          have d := ↑(Fintype.card ι);
                          have A := (List.map B l).sum;
                          have ε := (credit - w.m * (d / w.u)) / (w.u * (d + 1));
                          have t := sweep B E (d / w.u) l (w.u • (ε • 1 + A));
                          t.2.1 ≤ d / w.u ∧ ∀ (x : X), ¬∀ (i : J), G x i (t.1 i)
@one_pass : ∀ {ι J X : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq J]
  (B E : J → RhoFloor.Track73.Mat ι) (w : Rate) [inst_3 : Fintype J],
  (∀ (i : J), RhoFloor.Track73.Major (B i) (E i)) →
    ∀ (l : List J),
      l.Nodup →
        (∀ (i : J), i ∈ l) →
          0 < w.u →
            0 ≤ w.m →
              w.m * (↑(Fintype.card ι) / w.u) < ↑(Fintype.card J) * w.h →
                ∀ (v : X → RhoFloor.Track73.Vec ι),
                  (∀ (x : X), v x ⬝ᵥ v x = ↑(Fintype.card ι)) →
                    ∀ (G : X → J → Bool → Prop),
                      (∀ (x : X) (i : J) (b : Bool), G x i b → Valid w (B i) (E i) (v x) b) →
                        have d := ↑(Fintype.card ι);
                        have A := (List.map B l).sum;
                        have ε := (↑(Fintype.card J) * w.h - w.m * (d / w.u)) / (w.u * (d + 1));
                        have t := sweep B E (d / w.u) l (w.u • (ε • 1 + A));
                        t.2.1 ≤ d / w.u ∧ ∀ (x : X), ¬∀ (i : J), G x i (t.1 i)
@blocks : ∀ {ι J X : Type} [inst : Fintype ι] [DecidableEq ι] (B E : J → RhoFloor.Track73.Mat ι) (w : Rate)
  [inst_2 : Fintype J],
  (∀ (i : J), RhoFloor.Track73.Major (B i) (E i)) →
    0 < w.u →
      0 ≤ w.m →
        w.m * (↑(Fintype.card ι) / w.u) < ↑(Fintype.card J) * w.h →
          ∀ (v : X → RhoFloor.Track73.Vec ι),
            (∀ (x : X), v x ⬝ᵥ v x = ↑(Fintype.card ι)) →
              ∀ (G : X → J → Bool → Prop),
                (∀ (x : X) (i : J) (b : Bool), G x i b → Valid w (B i) (E i) (v x) b) →
                  ∃ y, ∀ (x : X), ¬∀ (i : J), G x i (y i)
@stream_eq : ∀ {ι J : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : DecidableEq J]
  (B E : J → RhoFloor.Track73.Mat ι) (P : ℚ) (l : List J) (S : RhoFloor.Track73.Mat ι),
  stream B E P l (List.map B l).sum S = sweep B E P l S
@twin_cover : ∀ {P L E : Type} (a : E → P) (b : E → L),
  (Function.Injective fun e => (a e, b e)) →
    ∀ [inst : Fintype E] (y : RhoFloor.Track73.Cube (Bool × E)),
      {j | y j = true}.card ≤ 2 → ∃ u v p, twins a b u v p = y
@twin_triples : ∀ {P L E : Type} (a : E → P) (b : E → L),
  (Function.Injective fun e => (a e, b e)) →
    ∀ [Fintype E] (S : Finset (Bool × E)),
      S.card ≤ 3 → ∀ (y : RhoFloor.Track73.Cube (Bool × E)), ∃ u v p, ∀ j ∈ S, twins a b u v p j = y j
twin_bias : have f := fun x => x 0 && x 1 ^^ x 2 && x 3;
{x | f x = true}.card = 6 ∧ Fintype.card (Fin 4 → Bool) = 16 ∧ 1 - 2 * 6 / 16 = 1 / 4
plane_counts : ∀ (q : ℕ),
  have p := q ^ 2 + q + 1;
  have m := 4 * p + (q + 1) * p;
  have n := 2 * ((q + 1) * p);
  (q + 5) * n + 8 * m = 2 * (q + 5) * m
plane4 : (Function.Injective fun e => (e.1, line4 e)) ∧
  (∀ (d : Fin 21), d ≠ 0 → ∃ i j, delta4 i - delta4 j = d ∧ ∀ (k l : Fin 5), delta4 k - delta4 l = d → k = i ∧ l = j) ∧
    (line4 (0, 1) = line4 (1, 0) ∧ line4 (1, 2) = line4 (5, 0) ∧ line4 (5, 4) = line4 (0, 0)) ∧
      4 * 21 + Fintype.card (Fin 21 × Fin 5) = 189 ∧ Fintype.card (Bool × Fin 21 × Fin 5) = 210
@factor : ∀ {A : Type} [inst : DecidableEq A] [inst_1 : Fintype A] (p : A → ℚ) (f : A → Bool → ℚ),
  ∑ x, mass p x * ∏ i, f i (x i) = ∏ i, ((1 - p i) * f i false + p i * f i true)
@chaos_pair : ∀ {A : Type} [inst : DecidableEq A] [inst_1 : Fintype A] (p : A → ℚ) (hp : ∀ (i : A), 0 ≤ p i ∧ p i ≤ 1)
  (s t : Finset A),
  ((independent p hp).e fun x => chaos p s x * chaos p t x) = if s = t then ∏ i ∈ s, 4 * p i * (1 - p i) else 0
@moment_ldl : ∀ {I Ω : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (d : RhoFloor.Track81.Law Ω)
  (l : I → RhoFloor.Track73.Vec I) (v : RhoFloor.Track73.Vec I) (b z : Ω → RhoFloor.Track73.Vec I),
  (∀ (i j : I), (d.e fun x => b x i * b x j) = if i = j then v i else 0) →
    (∀ (x : Ω) (i : I), z x i = l i ⬝ᵥ b x) → ∀ (i j : I), (d.e fun x => z x i * z x j) = ldl l v i j
@rounded : ∀ {P q : ℚ},
  0 ≤ q →
    q ≤ P →
      have c := roundUp P q;
      0 ≤ c ∧ c < 1 ∧ (1 - c ^ 2) * q ≤ c ∧ ∃ a, 0 ≤ a ∧ a < 1 ∧ a ≤ (1 - a ^ 2) * q ∧ c ≤ a + mesh ∧ (c - q) * P ≤ mesh
cubic_identity : ∀ (B t r u m h c : ℚ),
  0 < B →
    have a := t - h - u * B;
    have s := 2 * r - a / B;
    m * c - ((u + c) * B - t + h) * (1 - c ^ 2) =
      B * (c - r) ^ 2 * (c + s) + (a - B * r ^ 2 * s) * (1 - c) + (m - B * (1 - r) ^ 2 * (1 + s)) * c
@cubic_bound : ∀ {w : Rate} {B t r : ℚ}, RhoFloor.Track86.Cubic w B t r → Envelope w B t
constant_greedy : ∀ (d u : ℚ) (N : ℕ),
  0 < u →
    0 < N →
      have q := d / u / ↑N;
      have ψ := fun n => ↑n * q;
      ψ N = d / u ∧ ∀ (n : ℕ), ψ n = ψ (n + 1) - q ∧ q = ψ (n + 1) / ↑(n + 1)
@squareLift_eval : ∀ {I : Type} [inst : Fintype I] (v : I → ℝ) (x : RhoFloor.Track73.Cube I),
  (squareLift v) (Matrix.vecMulVec (spin x) (spin x)) = (∑ i, v i * ↑(RhoFloor.Track73.sign (x i))) ^ 2
@squareLift_ldl : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (v : I → ℝ) (l : I → RhoFloor.Track73.Vec I)
  (d : RhoFloor.Track73.Vec I), (∀ (k : I), 0 ≤ d k) → 0 ≤ (squareLift v) (ldl l d)
@extend_spins : ∀ {I : Type} [Fintype I] [DecidableEq I] (o : I) (F : RhoFloor.Track73.Mat I →ₗ[ℚ] ℝ) (r : ℝ),
  (∀ (x : RhoFloor.Track73.Cube I), x o = false → F (Matrix.vecMulVec (spin x) (spin x)) = r) →
    ∀ (X : RhoFloor.Track73.Mat I), Matrix.IsHermitian X → (∀ (i : I), X i i = 1) → F X = r
@sos_barrier : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {J K : Type} [inst_2 : Fintype J]
  [inst_3 : Fintype K] (o : I) (l : I → RhoFloor.Track73.Vec I) (d : RhoFloor.Track73.Vec I),
  (∀ (k : I), 0 ≤ d k) →
    Matrix.IsHermitian (ldl l d) →
      (∀ (i : I), ldl l d i i = 1) →
        ∀ (a b c : J → I) (y : J → Bool) (p : J → Fin 7 → ℝ),
          (∀ (j : J),
              (quadEq (ldl l d) o (a j) (b j) (c j) (y j) ∧ Vanishes (p j) fun u v => u && v ^^ y j) ∨
                xorEq (ldl l d) o (a j) (b j) (c j) (y j) ∧ Vanishes (p j) fun u v => u ^^ v ^^ y j) →
            ∀ (v : K → I → ℝ),
              ¬∀ (x : RhoFloor.Track73.Cube I),
                  x o = false →
                    ∑ k, (∑ i, v k i * ↑(RhoFloor.Track73.sign (x i))) ^ 2 +
                        ∑ j, (localLift o (a j) (b j) (c j) (p j)) (Matrix.vecMulVec (spin x) (spin x)) =
                      -1
@polarized : ∀ {ι : Type} [inst : Fintype ι] {B E : RhoFloor.Track73.Mat ι},
  Matrix.PosSemidef B →
    Matrix.IsHermitian E → Matrix.PosSemidef (B - E) → Matrix.PosSemidef (B + E) → RhoFloor.Track73.Major B E
@schur_drop : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {S B E : RhoFloor.Track73.Mat ι} {c : ℚ},
  Matrix.PosDef S →
    RhoFloor.Track73.Major B E →
      0 ≤ c →
        c < 1 →
          (1 - c ^ 2) * (S⁻¹ * B).trace ≤ c →
            have R := S + c • B;
            Matrix.PosDef (R - E) ∧
              Matrix.PosDef (R + E) ∧
                (1 / 2) • ((R - E)⁻¹ + (R + E)⁻¹) = (R - E * R⁻¹ * E)⁻¹ ∧
                  Matrix.PosSemidef (S⁻¹ - (1 / 2) • ((R - E)⁻¹ + (R + E)⁻¹))
@direct_drop : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {S B E D : RhoFloor.Track73.Mat ι} {c : ℚ},
  Matrix.PosDef S →
    RhoFloor.Track73.Major B E →
      Matrix.PosSemidef D →
        0 ≤ c →
          c < 1 →
            (1 - c ^ 2) * (S⁻¹ * B).trace ≤ c →
              have R := S + c • B;
              have H := R - RhoFloor.Track73.sign (pick D R E) • E;
              Matrix.PosDef H ∧ RhoFloor.Track73.phi D H ≤ RhoFloor.Track73.phi (B + D) S - (S⁻¹ * B).trace
shared_rates : CycleRate 3 { u := 13 / 50, m := 64 / 25, h := 896 / 1000 } (29 / 25) ∧
  CycleRate 5 { u := 21 / 100, m := 189 / 50, h := 949 / 1000 } (9 / 10) ∧
    CycleRate 7 { u := 185 / 1000, m := 474 / 100, h := 949 / 1000 } (19 / 25)
@shared_cycles : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] {l : ℕ} (s b d : J × Fin l → I),
  Odd l →
    0 < Fintype.card I →
      ∀ (w : Rate) (a : ℚ),
        CycleRate l w a →
          (4 * l - 1) * Fintype.card I ≤ Fintype.card J →
            ∃ y, ∀ (x : RhoFloor.Track73.Cube I), ¬∀ (j : J) (k : Fin l), cycleMap s b d x (j, k) = y j
offset069f : ∀ (a b c d : Bool),
  RhoFloor.Track73.sign (RhoFloor.Track73.Atlas.table 1695 ![a, b, c, d]) *
      (-RhoFloor.Track73.sign c - RhoFloor.Track73.sign d) =
    1 + RhoFloor.Track73.sign c * RhoFloor.Track73.sign d
triangle_sum : ∀ (a b c : Bool),
  3 + RhoFloor.Track73.sign a * RhoFloor.Track73.sign b + RhoFloor.Track73.sign b * RhoFloor.Track73.sign c +
        RhoFloor.Track73.sign c * RhoFloor.Track73.sign a =
      2 * |RhoFloor.Track73.sign a + RhoFloor.Track73.sign b + RhoFloor.Track73.sign c| ∧
    1 ≤ |RhoFloor.Track73.sign a + RhoFloor.Track73.sign b + RhoFloor.Track73.sign c| ∧
      |RhoFloor.Track73.sign a + RhoFloor.Track73.sign b + RhoFloor.Track73.sign c| ≤ 3
@pair_rank : ∀ {I : Type} [inst : Fintype I] (u v : RhoFloor.Track73.Vec I), Matrix.rank (cross u v) ≤ 2
@triangle_signal : ∀ {I J : Type} [inst : Fintype I] (p q : J → Fin 3 → I) (a b c : J → I) (j : J),
  Signal RhoFloor.Track73.liftSign (fun x s => ∀ (k : Fin 3), triMap p q a b c x j k = s) 3
@triangles069f : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (p q : J → Fin 3 → I) (a b c : J → I),
  9 * (Fintype.card I + 1) ≤ 2 * Fintype.card J → RhoFloor.Track73.Avoid (triMap p q a b c)
@UV.prob_ok : ∀ {n r : ℕ} (i : UV.Atom n r), 0 ≤ UV.prob i ∧ UV.prob i ≤ 1
@UV.leaves_exact : ∀ {n r : ℕ} (y : UV.Leaf n r → Bool) (x : RhoFloor.Track73.Cube (UV.Atom n r)) (e : UV.Leaf n r),
  (x (UV.ua e) && x (UV.va e) ^^ UV.sample y x (Sum.inr e)) = y e
@UV.true_gram : ∀ {n r : ℕ} (y : UV.Leaf n r → Bool) (i j : UV.Index n r),
  ((UV.law y).e fun x => RhoFloor.Track73.liftSign x i * RhoFloor.Track73.liftSign x j) = ldl (UV.row y) UV.pivot i j
@UV.pivot_floor : ∀ {n r : ℕ} (i : UV.Index n r), 1 / 6 ≤ UV.pivot i
@UV.leaf_equations : ∀ {n r : ℕ} (y : UV.Leaf n r → Bool) (e : UV.Leaf n r),
  quadEq (ldl (UV.row y) UV.pivot) none (some (Sum.inl (UV.ua e))) (some (Sum.inl (UV.va e))) (some (Sum.inr e)) (y e)
@UV.node_equations : ∀ {n r : ℕ} (y : UV.Leaf n r → Bool) (c : UV.Cell n) (w : Fin 3 ↪ UV.Node r) (s : Bool),
  xorEq (ldl (UV.row y) UV.pivot) none (UV.node c (w 0)) (UV.node c (w 1)) (UV.node c (w 2)) s
@UV.valiant_pd : ∀ {n r : ℕ} (y : UV.Leaf n r → Bool),
  1 ≤ n →
    3 ≤ r →
      ∀ (tree : UV.Cell n → Fin (r - 2) → Fin 3 ↪ UV.Node r) (s : UV.Cell n → Fin (r - 2) → Bool),
        have X := ldl (UV.row y) UV.pivot;
        UnitLower (UV.row y) UV.stage ∧
          Matrix.PosDef X ∧
            (∀ (i : UV.Index n r), 1 / 6 ≤ UV.pivot i ∧ X i i = 1) ∧
              (∃ i, UV.pivot i = 1 / 6) ∧
                (∀ (e : UV.Leaf n r),
                    quadEq X none (some (Sum.inl (UV.ua e))) (some (Sum.inl (UV.va e))) (some (Sum.inr e)) (y e)) ∧
                  (∀ (c : UV.Cell n) (k : Fin (r - 2)),
                      xorEq X none (UV.node c ((tree c k) 0)) (UV.node c ((tree c k) 1)) (UV.node c ((tree c k) 2))
                        (s c k)) ∧
                    ∀ (i j : UV.Index n r),
                      X i j = (UV.law y).e fun x => RhoFloor.Track73.liftSign x i * RhoFloor.Track73.liftSign x j
```
