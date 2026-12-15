# Track 84 · Reversibility and non-sharing

The umbrella [Track84.lean](../../../RhoFloor/Frontier/Track84.lean) exports `RhoFloor.Track84.track84_master_capstone`. Its 221 conjuncts are printed below in proof order. The [proof guide](PROOF_DRAFT.md) gives the constructions and corrections. [Status](TRACK84_LEAN_STATUS.md) records the build, kernel checks and finite tests.

## What the costs mean

All signal values lie in `B = ZMod 2`. A Track 67 program starts with all affine input signals. Each paid step adds a product of two available signals and closes under linear combinations. `Computes F k` allows padding to exactly k steps. `Exact F k` also rules out every smaller budget. `SectionOf F G` requires only `F (G (F x)) = F x`. All maps themselves are total. A section cost bound quantifies over these total extensions. `Dirty F G t` uses Track 67 reversible reachability with clean scratch and designated garbage G.

## Main results

| Family and hypotheses | Kernel-checked conclusion |
|---|---|
| Arbitrary widths n and m, `Computes F s` | A section factors as affine L plus linear R applied to H of an affine observation. Both core widths are at most 3s. For s ≥ 1 its degree is at most 3s. A section budget k satisfies k² ≤ 16(3s+1)2^(3s). |
| Surjection, then bijection | Observation width ≤ 2s and output width ≤ n+s−m. For a permutation and s ≥ 1, inverse degree ≤ 2s, core output width ≤ s. |
| Masked linear map on two m-bit blocks | Bijective iff every nonempty principal minor is zero iff every nonempty induced vertex set has a sink. Both directions then cost at most m. |
| Cyclic map, m ≥ 2 | Forward MC = m. Minimum section cost = 2m−2. |
| Broken cycle, 2 ≤ t < m | A permutation on 2m−1 bits. Forward MC lies in [m,m+t−2]. Inverse MC lies in [2m−2t−⌈m/t⌉,2m+t−4], with truncated natural subtraction. |
| Same permutation | One saved input bit and t−2 clean scratch bits suffice at m+2(t−2) Toffolis. Clean cost dominates inverse MC. For t ≥ 4N, N ≥ 1 and m = 2t², the inverse/forward ratio is within 1/N of 2 and the clean/saved-budget ratio is at least 2−1/N. At (64,6), inverse/forward ≥ 105/68 > 3/2. |
| Any permutation and any k-gate program | k Toffolis suffice with k garbage bits. Minimizing over arbitrary garbage gives exactly MC. A t-Toffoli realization with garbage G gives MC(G ∘ F⁻¹) ≤ Tclean(F)+t and Tclean(F) ≤ t+2k′ for any budget k′ computing G ∘ F⁻¹. |
| Parity-check family, s ≥ 3, b ≥ 1 | Forward MC = bs. Minimum section cost **equals b(2s−2)**, improving the proposed upper bound. The ratio is exactly 2−2/s for every b. |
| Surjection computed in s steps, d ≥ 2, h ∈ RM(d), h ∘ F affine | An affine piece of codimension ≤ s works simultaneously for every forced signal. Bias ≥ 2^(−ds) and ≥ 2^(−m). For each integer exponent a with bias ≤ 2^(−a), a ≤ min(ds,m). The quadratic polar rank is ≤ 2s. |
| Linear code with r-bit symbols, b blocks and attained positive distance δ | For d ≥ 2 and a ≤ ds the Track 61 distance expression is bounded by b max(r,s)+d−2+max(r,s). For a surjection F computed in s steps and an injective coded sum of forced RM(d) symbols satisfying the full Track 58 gap predicate, the same bound holds. For r ≥ 2 the exterior estimate requires the supported mask hypothesis in `mask_ceiling`. |
| Disjoint total maps of positive ranks r₁,r₂ modulo quadratics | Joint MC ≥ r₁+r₂+2, even without degree upper bounds. Exact pair costs are 10 for GF(16) inversion, 12 for inverse χ₅, and 8 for the **two-pass** cyclic section H3. |
| Odd χ, m ≥ 1 | Forward MC = 2m+1. Inverse MC = 3m. |
| Cubing in a finite field with any binary linear chart of width 2m+1, m ≥ 1 | Track 61 gives forward MC ≥ 3m. The inverse has full rank at degree m+1 and MC ≥ 3m. The two lower bounds have ratio one. |
| Track 67 `uniformPerm n` for every n | Its cube is the identity. Inverse MC ≤ 2 MC and clean cost ≤ 6 MC. |
| Four-control X | MC = 3 and clean Toffoli count = 5. |
| Universal one-AND truth table, n ≥ 2 | Exact forward MC = (n+1 choose 2). The explicit section `recover` costs at most 3n²+n−6. |

### Qualifications

* **Cyclic degree.** The proposed cubic section for m = 3 cannot exist. The theorem `no_cubic_section` proves the obstruction for every extension. The four-gate `H3` is the actual two-pass map. Its pair cost is proved for the full map on independent blocks.
* **Exterior masks.** One mask per supported block is an extra assumption. The finite verifier gives a two-symbol-bit example at b = 1 with δ = 1 where both Track 51 obstructions hold for parameter 2. The proof guide explains why a universal ceiling of br+d would fail.
* **Interpretation of ratios.** The clean lower bound is relative to a feasible one-bit budget. There is no matching upper bound of 2 on the clean/dirty ratio here. The Gold comparison concerns the two certificates, without asserting equality of optimal circuits. The claim about 64 uses the explicit choice t = 6. The floor of √32 is 5.
* **Boundary cases.** `core_width` and the synthesis bounds include s = 0. An identity wire may have degree one at zero AND cost. The uniform degree statement consequently requires s ≥ 1. The formalization treats the specified x³ Gold power, without making a claim about other exponents or depth-one optimum on five bits.

## Complete component types

These are the outputs of `#check @RhoFloor.Track84.<name>` with proof terms enabled, in the order of the capstone. Lean shortens names in the opened namespaces. The signatures below include intermediate lemmas as well as the final applications.

```text
balanced_split : ∀ (n : ℕ), ∃ j ≤ n, (2 ^ (n - j) + (n + 1) * 2 ^ j) ^ 2 ≤ 16 * (n + 1) * 2 ^ n
@bounded_section : ∀ {n m s : ℕ} {F : Cube n → Cube m},
  Computes F s → ∃ G k, SectionOf F G ∧ Computes G k ∧ k ^ 2 ≤ 16 * (3 * s + 1) * 2 ^ (3 * s)
@bounded_cleanup : ∀ {n s : ℕ} (F : Equiv.Perm (Cube n)),
  Computes (⇑F) s → MC ⇑(Equiv.symm F) ^ 2 ≤ 16 * (3 * s + 1) * 2 ^ (3 * s) ∧ Tclean F ≤ 2 * (s + MC ⇑(Equiv.symm F))
@repeated : ∀ {X I J : Type} {k : ℕ} {S : Space X} (s : Finset I) {f : I → J → Word X},
  (∀ i ∈ s, ∃ P, Program S k P ∧ ∀ (j : J), f i j ∈ P) → ∃ Q, Program S (s.card * k) Q ∧ ∀ i ∈ s, ∀ (j : J), f i j ∈ Q
@copies_cost : ∀ {I J : Type} {k b : ℕ} {F : Word I → Word J}, Computes F k → Computes (copies b F) (b * k)
@copies_section : ∀ {I J : Type} {b : ℕ} {F : Word I → Word J} {G : Word J → Word I},
  SectionOf F G → SectionOf (copies b F) (copies b G)
@route : ∀ {X I : Type} {S : Space X} [inst : LinearOrder I] (s : Finset I),
  s.Nonempty →
    ∀ (g : I → Word X),
      (∀ (i : I), g i ∈ S) →
        ∀ {a : Word X},
          a ∈ S →
            ∃ P,
              Program S (s.card - 1) P ∧
                ∃ f,
                  (∀ (i : I), f i ∈ P) ∧
                    ∑ i ∈ s, f i = a ∧ ∀ i ∈ s, ∀ (x : X), f i x ≠ 0 → a x ≠ 0 ∧ ∀ j ∈ s, g j x = 0 → g i x = 0 ∧ i ≤ j
@flat_tensor : ∀ {m d : ℕ} {f : RhoFloor.Track80.Signal m} {S : Submodule B (Cube m)} {y : Cube m},
  2 ≤ d →
    f ∈ RhoFloor.Track58.RM (Cube m) d →
      FlatOn S y f → ∀ (v : Fin d → ↥S), (RhoFloor.Track58.Phi_d d f fun i => ↑(v i)) = 0
@bias_floor : ∀ {m d : ℕ} {f : RhoFloor.Track80.Signal m},
  2 ≤ d → f ∈ RhoFloor.Track58.RM (Cube m) d → (1 / 2) ^ m ≤ RhoFloor.Track58.bias d f
@bias_ceiling : ∀ {n m s : ℕ} {F : Cube n → Cube m} {d : ℕ} {f : RhoFloor.Track80.Signal m},
  Computes F s →
    Function.Surjective F →
      2 ≤ d →
        f ∈ RhoFloor.Track58.RM (Cube m) d →
          f ∘ F ∈ RhoFloor.Track80.A n →
            (1 / 2) ^ (d * s) ≤ RhoFloor.Track58.bias d f ∧ (1 / 2) ^ m ≤ RhoFloor.Track58.bias d f
@analytic_rank : ∀ {n m s : ℕ} {F : Cube n → Cube m} {d a : ℕ} {f : RhoFloor.Track80.Signal m},
  Computes F s →
    Function.Surjective F →
      2 ≤ d →
        f ∈ RhoFloor.Track58.RM (Cube m) d →
          f ∘ F ∈ RhoFloor.Track80.A n →
            RhoFloor.Track58.bias d f ≤ (1 / 2) ^ a → a ≤ d * s ∧ a ≤ m ∧ (d = 2 → a ≤ 2 * s)
affine_RM : ∀ (n : ℕ), RhoFloor.Track80.A n ≤ RhoFloor.Track58.RM (Cube n) 1
@program_circuit : ∀ {n k : ℕ} {P : RhoFloor.Track80.Bank n},
  Program (RhoFloor.Track80.A n) k P → ∃ C, C.mcSize = k ∧ P ≤ RhoFloor.Track58.wires C.gates
@product_cost : ∀ {X I : Type} {S : Space X},
  1 ≤ S → ∀ (s : Finset I) (a : I → Word X), (∀ i ∈ s, a i ∈ S) → ∃ P, Program S (s.card - 1) P ∧ ∏ i ∈ s, a i ∈ P
@breaker_cost : ∀ {m : ℕ} {M : Finset (Fin m)} {a : Fin m}, a ∈ M → Computes (breaker M a) (M.card - 2)
@breaker_reset : ∀ {m : ℕ} {M : Finset (Fin m)} {a : Fin m}, a ∈ M → ∀ (c : Word (Controls a)), ∃ j, breaker M a c j = 0
@breaker_varies : ∀ {m : ℕ} {M : Finset (Fin m)} {a : Fin m},
  a ∈ M → 2 ≤ M.card → ∀ (i : Fin m), ∃ u v, breaker M a u i + breaker M a v i = 1
@breaker_pin : ∀ {m : ℕ} {M : Finset (Fin m)} {a : Fin m},
  a ∈ M →
    ∀ {b i : Fin m},
      b ∈ M →
        b < i →
          (∀ j ∈ M, j ≤ b ∨ i ≤ j) →
            ∀ (z : Word (Option ↥(exposed M b i))),
              (breaker M a fun j => pin b i (exposed M b i) z ↑j) = pin b i (exposed M b i) z
@breaker_inverse : ∀ {m : ℕ} {M : Finset (Fin m)} {a : Fin m} [inst : NeZero m],
  a ∈ M →
    Function.LeftInverse (twoPass (breaker M a)) (cycleMap (breaker M a)) ∧
      Function.RightInverse (twoPass (breaker M a)) (cycleMap (breaker M a))
@broken_lower : ∀ {m t k : ℕ} {a : Fin m} [inst : NeZero m] (h : 2 ≤ t) (h' : t < m),
  a ∈ marks h h' →
    ∀ {G : PairBits (Controls a) m → PairBits (Controls a) m},
      SectionOf (cycleMap (breaker (marks h h') a)) G → Computes G k → 2 * m - 2 * t - gap m t ≤ k
@broken_bounds : ∀ {m t : ℕ} {a : Fin m} [inst : NeZero m] (h : 2 ≤ t) (h' : t < m) (ha : a ∈ marks h h'),
  have F := brokenPerm ha;
  Fintype.card (Controls a ⊕ Fin m) = 2 * m - 1 ∧
    Computes (⇑F) (m + t - 2) ∧
      (∀ (k : ℕ), Computes (⇑F) k → m ≤ k) ∧
        Computes (⇑(Equiv.symm F)) (2 * m + t - 4) ∧
          ∀ (k : ℕ), Computes (⇑(Equiv.symm F)) k → 2 * m - 2 * t - gap m t ≤ k
@dirty_lower : ∀ {n g t : ℕ} {F : Equiv.Perm (Cube n)} {G : Cube n → Cube g}, Dirty F G t → MC ⇑F ≤ t
@dirty_optimum : ∀ {n : ℕ} (F : Equiv.Perm (Cube n)),
  (∃ G, Dirty F G (MC ⇑F)) ∧ ∀ (g t : ℕ) (G : Cube n → Cube g), Dirty F G t → MC ⇑F ≤ t
@saved_affine : ∀ {n g : ℕ} {G : Cube n → Cube g} (F : Equiv.Perm (Cube n)),
  aff (coords G) ≤ inputs n → Computes (G ∘ ⇑(Equiv.symm F)) (MC ⇑(Equiv.symm F)) ∧ MC ⇑(Equiv.symm F) ≤ Tclean F
@singleton_bound : ∀ {b r δ : ℕ} {C : Submodule B (Fin b → Cube r)},
  Distance C δ → 1 ≤ δ ∧ δ ≤ b ∧ Module.finrank B ↥C ≤ r * (b - δ + 1)
@code_ceiling : ∀ {s b r d a δ : ℕ} {C : Submodule B (Fin b → Cube r)},
  Distance C δ → 2 ≤ d → a ≤ d * s → Module.finrank B ↥C + d - 3 + (δ * a + d - 1) / d ≤ b * max r s + d - 2 + max r s
@exterior_ceiling : ∀ {b r d δ : ℕ} {C : Submodule B (Fin b → Cube r)},
  Distance C δ →
    2 ≤ r → ∀ {e : ℕ}, e ≤ δ → Module.finrank B ↥C + e ≤ b * r + 1 ∧ Module.finrank B ↥C + d + e - 1 ≤ b * r + d
@forced_code_ceiling : ∀ {n m s : ℕ} {F : Cube n → Cube m} {b r d a δ : ℕ} {C : Submodule B (Fin b → Cube r)},
  Computes F s →
    Function.Surjective F →
      Distance C δ →
        2 ≤ d →
          ∀ {f : RhoFloor.Track80.Signal m},
            f ∈ RhoFloor.Track58.RM (Cube m) d →
              f ∘ F ∈ RhoFloor.Track80.A n →
                RhoFloor.Track58.bias d f ≤ (1 / 2) ^ a →
                  Module.finrank B ↥C + d - 3 + (δ * a + d - 1) / d ≤ b * max r s + d - 2 + max r s
@polar_bias : ∀ {m : ℕ} (f : RhoFloor.Track80.Signal m) (hf : f ∈ RhoFloor.Track58.RM (Cube m) 2),
  RhoFloor.Track58.bias 2 f = (1 / 2) ^ Module.finrank B ↥(polar f hf).range
@symplectic_ceiling : ∀ {n m s : ℕ} {F : Cube n → Cube m},
  Computes F s →
    Function.Surjective F →
      ∀ {f : RhoFloor.Track80.Signal m} (hf : f ∈ RhoFloor.Track58.RM (Cube m) 2),
        f ∘ F ∈ RhoFloor.Track80.A n → Module.finrank B ↥(polar f hf).range ≤ 2 * s
@full_turn : ∀ {m : ℕ}, ↑m + ↑m + 1 = 0
@rotate_chi : ∀ {m : ℕ} (x : RingBits m),
  (shuffle (RhoFloor.Track84.rotation m)) (rowChi m x) = chi m ((shuffle (RhoFloor.Track84.rotation m)) x)
@chi_equation : ∀ {m : ℕ} (x : RingBits m) (i : RingIx m), rowChi m x i = x i + resets (rowChi m x) i * x (i + -1)
@scan_chi : ∀ {m : ℕ} (x : RingBits m) (k : ℕ),
  m + 1 ≤ k → RhoFloor.Track84.scan (-1) (resets (rowChi m x)) (rowChi m x) k = x ↑k
row_cost : ∀ (m : ℕ), Computes (rowBack m) (3 * m)
@segment_next : ∀ {m : ℕ} (r : RingIx m) (k : ℕ),
  RhoFloor.Track84.segment r (k + 1) = insert (r + ↑m + ↑(k + 1)) (RhoFloor.Track84.segment r k)
@segment_card : ∀ {m : ℕ} (r : RingIx m) {k : ℕ}, k ≤ m → (RhoFloor.Track84.segment r k).card = k + 1
@segment_inj : ∀ {m : ℕ}, 1 ≤ m → Function.Injective fun r => RhoFloor.Track84.segment r m
@trail_back : ∀ {m : ℕ} (r : RingIx m), trail r m = coords (rowBack m) (r + ↑m)
@trail_top : ∀ {m : ℕ} (r : RingIx m) (k : ℕ),
  trail r k + mon (coords id) (RhoFloor.Track84.segment r k) ∈ inputs (2 * m + 1) ^ k
@top_indicator : ∀ {n : ℕ} (s t : Finset (Fin n)),
  s.card = t.card → (moment (mon (coords id) sᶜ)) (mon (coords id) t) = if s = t then 1 else 0
@extend_dim : ∀ {X : Type} [Fintype X] {J : Type} [inst : Fintype J] {S : Space X},
  1 ≤ S → ∀ (v : J → Word X), dim (S ⊔ aff v) ≤ dim S + Fintype.card J
@split_bank : ∀ {m : ℕ} {X C : Type} (z : X → PairBits C m),
  aff (coords z) = aff (coords (ctrl ∘ z)) ⊔ aff (coords (dataBit ∘ z))
@saved_move : ∀ {m k : ℕ} {X I C : Type} [Fintype X] [Nonempty X] [inst : Fintype I] [inst_1 : NeZero m]
  [inst_2 : Fintype C],
  Fintype.card C + k + 1 + m ≤ Fintype.card I →
    ∀ (z : X → PairBits C m) {μ : Word C → Cube m},
      Computes μ k →
        Move I (aff (coords z)) (aff (coords (cycleMap μ ∘ z)) ⊔ aff fun x => coords (dataBit ∘ z) 0) (m + 2 * k)
@shuffle_span : ∀ {n : ℕ} {X I : Type} (e : Fin n ≃ I) (z : X → Cube n),
  aff (coords (⇑(shuffle e) ∘ z)) = aff (coords z)
@shuffle_cost : ∀ {n : ℕ} {I : Type} (e : Fin n ≃ I) (F : Equiv.Perm (Word I)) (k : ℕ),
  Computes (⇑(((shuffle e).trans F).trans (shuffle e).symm)) k → Computes (⇑F) k
@one_bit_cliff : ∀ {m t : ℕ} [inst : NeZero m] (h : 2 ≤ t) (h' : t < m) {a : Fin m} (ha : a ∈ marks h h')
  (e : Fin (2 * m - 1) ≃ Controls a ⊕ Fin m),
  have F := ((shuffle e).trans (brokenPerm ha)).trans (shuffle e).symm;
  Dirty F (fun x x_1 => dataBit ((shuffle e) x) 0) (m + 2 * (t - 2)) ∧
    2 * m - 2 * t - gap m t ≤ MC ⇑F.symm ∧
      MC ⇑F.symm ≤ Tclean F ∧
        Reach (withAux id 0 (t - 2)) (withAux (⇑F) (fun x x_1 => dataBit ((shuffle e) x) 0) (t - 2)) (m + 2 * (t - 2))
@cube_block : ∀ {b m d : ℕ} (f : Word (Cube m)) (i : Fin b) (v : Fin d → Fin b → Cube m) (z : Fin b → Cube m),
  (RhoFloor.Track58.cube d v) (f ∘ fun u => u i) z = (RhoFloor.Track58.cube d fun j => v j i) f (z i)
@block_bias : ∀ {b n m r s d : ℕ} {C : Submodule B (Fin b → Cube r)} {F : Cube n → Cube m}
  {H : Cube r →ₗ[B] Word (Cube m)},
  Computes F s →
    Function.Surjective F →
      2 ≤ d →
        (∀ (u : Cube r), H u ∈ RhoFloor.Track58.RM (Cube m) d ∧ H u ∘ F ∈ vars (Fin n)) →
          ∀ (x : ↥C),
            (blockMap C H) x ∈ RhoFloor.Track58.RM (Fin b → Cube m) d →
              (1 / 2) ^ (weight ↑x * (d * s)) ≤ RhoFloor.Track58.bias d ((blockMap C H) x)
@track61_code_wall : ∀ {b n m r s d a δ : ℕ} {C : Submodule B (Fin b → Cube r)} {F : Cube n → Cube m}
  {H : Cube r →ₗ[B] Word (Cube m)},
  Computes F s →
    Function.Surjective F →
      2 ≤ d →
        Distance C δ →
          (∀ (u : Cube r), H u ∈ RhoFloor.Track58.RM (Cube m) d ∧ H u ∘ F ∈ vars (Fin n)) →
            Function.Injective ⇑(blockMap C H) →
              RhoFloor.Track58.Gap d a (blockMap C H).range →
                a ≤ δ * (d * s) ∧
                  Module.finrank B ↥(blockMap C H).range + d - 3 + (a + d - 1) / d ≤ b * max r s + d - 2 + max r s
@core_width : ∀ {n m s : ℕ} {F : Cube n → Cube m},
  Computes F s →
    ∃ G j k, SectionOf F G ∧ Factor G j k ∧ j ≤ 3 * s ∧ k ≤ 3 * s ∧ (Function.Surjective F → j ≤ 2 * s ∧ k + m ≤ n + s)
@factor_extract : ∀ {n m k j : ℕ} {G : Cube m → Cube n},
  Factor G j k →
    ∃ T H, aff (coords T) ≤ RhoFloor.Track80.A m ∧ aff (coords G) ≤ RhoFloor.Track80.A m ⊔ aff (coords (H ∘ T))
@factor_cost : ∀ {n m k j : ℕ} {G : Cube m → Cube n}, Factor G j k → ∃ H, ∀ (t : ℕ), Computes H t → Computes G t
@factor_degree : ∀ {n m k s j : ℕ} {G : Cube m → Cube n},
  Factor G j k → 1 ≤ s → j ≤ s → aff (coords G) ≤ RhoFloor.Track80.A m ^ s
@universal_core : ∀ {n m s : ℕ} {F : Cube n → Cube m},
  Computes F s →
    1 ≤ s →
      ∃ G j k,
        SectionOf F G ∧
          Factor G j k ∧
            j ≤ 3 * s ∧
              k ≤ 3 * s ∧
                (Function.Surjective F → j ≤ 2 * s ∧ k + m ≤ n + s) ∧
                  aff (coords G) ≤ RhoFloor.Track80.A m ^ (3 * s) ∧ ∃ H, ∀ (t : ℕ), Computes H t → Computes G t
@bijective_core : ∀ {n s : ℕ} (F : Equiv.Perm (Cube n)),
  Computes (⇑F) s →
    1 ≤ s →
      ∃ j k,
        Factor (⇑(Equiv.symm F)) j k ∧
          j ≤ 2 * s ∧ j ≤ 3 * s - 1 ∧ k ≤ s ∧ aff (coords ⇑(Equiv.symm F)) ≤ RhoFloor.Track80.A n ^ (2 * s)
@chain : ∀ {X : Type} {S T P Q : Space X} {k j : ℕ}, Program S k P → Program T j Q → T ≤ P → Program S (k + j) (P ⊔ Q)
@RhoFloor.Track84.pad : ∀ {X : Type} {S P : Space X} {k j : ℕ}, Program S j P → j ≤ k → Program S k P
@series : ∀ {X : Type} {S P Q : Space X} {k j : ℕ}, Cost S P k → Cost P Q j → Cost S Q (k + j)
@batch : ∀ {X I : Type} {S : Space X} (s : Finset I) {a b : I → Word X},
  (∀ i ∈ s, a i ∈ S) → (∀ i ∈ s, b i ∈ S) → ∃ P, Program S s.card P ∧ ∀ i ∈ s, a i * b i ∈ P
@products : ∀ {X I : Type} {S : Space X} [inst : Fintype I] {a b : I → Word X},
  (∀ (i : I), a i ∈ S) → (∀ (i : I), b i ∈ S) → ∃ P, Program S (Fintype.card I) P ∧ ∀ (i : I), a i * b i ∈ P
@precompose : ∀ {X Y : Type} {S P : Space X} {k : ℕ},
  Program S k P →
    ∀ (e : Y → X), Program (Submodule.map (LinearMap.funLeft B B e) S) k (Submodule.map (LinearMap.funLeft B B e) P)
@subst_aff : ∀ {X Y I : Type} (v : I → Word X) (e : Y → X),
  Submodule.map (LinearMap.funLeft B B e) (aff v) = aff fun i => v i ∘ e
@restrict_power : ∀ {X Y I : Type} {d : ℕ} {v : I → Word X} {f : Word X} {U : Space Y} (e : Y → X),
  1 ≤ U → (∀ (i : I), v i ∘ e ∈ U) → f ∈ aff v ^ d → f ∘ e ∈ U ^ d
@detector : ∀ {X I : Type} {S P : Space X} {k d : ℕ} [Fintype X] [inst : Fintype I] [Nonempty I]
  [inst_2 : DecidableEq I],
  1 ≤ S →
    Program S k P →
      ∀ (D : Word X →ₗ[B] Word I),
        (∀ f ∈ S ^ (d + 1), D f = 0) →
          (∀ (i : I), ∃ f ∈ P, ∀ (j : I), D f j = if j = i then 1 else 0) → Fintype.card I + d ≤ k
@rectangles : ∀ {I J : Type} {k : ℕ} [Fintype I] [inst : Fintype J] [Nonempty J] [inst_2 : DecidableEq J]
  {P : Space (Word I)},
  Program (vars I) k P →
    ∀ (u v w z : J → Word I),
      (∀ (j : J), u j + v j = w j + z j) →
        (∀ (i : J), ∃ f ∈ P, ∀ (j : J), f (u j) + f (v j) + (f (w j) + f (z j)) = if j = i then 1 else 0) →
          Fintype.card J ≤ k
@cycle_forward : ∀ {C : Type} {m k : ℕ} [inst : NeZero m] [Fintype C] {μ : Word C → Cube m},
  Computes (cycleMap μ) k → (∀ (i : Fin m), ∃ a b, μ a i + μ b i = 1) → m ≤ k
@pin_aff : ∀ {m : ℕ} (b i : Fin m) (s : Finset (Fin m)) (j : Fin m), coords (pin b i s) j ∈ vars (Option ↥s)
@cyclic_exact : ∀ {m : ℕ} [inst : NeZero m],
  2 ≤ m →
    Exact (cyclic m) m ∧
      SectionOf (cyclic m) (twoPass id) ∧
        Computes (twoPass id) (2 * m - 2) ∧
          ∀ (G : PairBits (Fin m) m → PairBits (Fin m) m),
            SectionOf (cyclic m) G → ∀ (j : ℕ), Computes G j → 2 * m - 2 ≤ j
@minors_iff : ∀ {m : ℕ} {M : Matrix (Fin m) (Fin m) B}, ZeroMinors M ↔ DAG M
@masked_injective : ∀ {m : ℕ} {M : Matrix (Fin m) (Fin m) B}, Function.Injective (masked M) ↔ DAG M
@masked_inverse : ∀ {m : ℕ} {M : Matrix (Fin m) (Fin m) B},
  DAG M → ∃ G, Function.LeftInverse G (masked M) ∧ Computes G m
@dag_characterization : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) B),
  Computes (masked M) m ∧
    (Function.Bijective (masked M) ↔ ZeroMinors M) ∧
      (ZeroMinors M ↔ DAG M) ∧ (DAG M → ∃ G, Function.LeftInverse G (masked M) ∧ Computes G m)
@routed_parity : ∀ {s : ℕ} {f : Bool → Fin s → Word (Word (Target s))},
  Routes s f → ∀ (y : Word (Target s)) (l : Bool), ∑ i, routed f y l i = ∑ i, y (Sum.inl (l, i))
@routed_product : ∀ {s : ℕ} {a : Fin s} {f : Bool → Fin s → Word (Word (Target s))},
  Routes s f →
    ∀ (x : Word (Domain a)) (i : Fin s),
      have y := parityMap a x;
      routed f y false i * routed f y true i = checkBit i y
@parity_upper : ∀ {s : ℕ} (a : Fin s), ∃ G, SectionOf (parityMap a) G ∧ Computes G (2 * s - 2)
@hole_sum : ∀ {s : ℕ} (p q : Fin s) (c : B), ∑ i, hole p c i = ∑ i, hole q c i
@vertex_forced : ∀ {s : ℕ} (a p : Fin s) (l : Bool) (c : B),
  have y := vertex a p l c;
  (∃ x, parityMap a x = y) ∧
    ∀ (x : Word (Domain a)),
      parityMap a x = y → ∀ (r : Bool) (i : Fin s), lane x r i = hole p (if r = l then c else 0) i
@third_low : ∀ {I : Type} (u v w : Word I), vars I ^ 2 ≤ (third u v w).ker
inv4_correct : ∀ (x : Cube 4), inv4 0 = 0 ∧ (x ≠ 0 → gf16Mul x (inv4 x) = ![1, 0, 0, 0])
inv4_rank : 4 ≤ cubicRank inv4
inv4_cost : Computes inv4 5
inv4_pair : Exact inv4 5 ∧ Exact (duo inv4 inv4) 10
@aux_span : ∀ {n g : ℕ} (F : Cube n → Cube n) (G : Cube n → Cube g) (r : ℕ),
  aff (withAux F G r) = aff (coords F) ⊔ aff (coords G)
aux_start : ∀ (n g r : ℕ), aff (withAux id 0 r) = inputs n
@dirty_compile : ∀ {n k : ℕ} {F : Equiv.Perm (Cube n)},
  Computes (⇑F) k → ∃ G, Reach (withAux id 0 0) (withAux (⇑F) G 0) k
@cost_subst : ∀ {k : ℕ} {X Y I J : Type} {v : I → Word X} {w : J → Word X},
  Cost (aff v) (aff w) k → ∀ (e : Y → X), Cost (aff fun i => v i ∘ e) (aff fun i => w i ∘ e) k
@dirty_trade : ∀ {n g k t : ℕ} {F : Equiv.Perm (Cube n)} {G : Cube n → Cube g},
  Dirty F G t →
    Computes (G ∘ ⇑(Equiv.symm F)) k →
      Computes (G ∘ ⇑(Equiv.symm F)) (Tclean F + t) ∧
        Tclean F ≤ t + 2 * k ∧ (aff (coords G) ≤ inputs n → Computes (G ∘ ⇑(Equiv.symm F)) (Tclean F))
@order_three : ∀ {n : ℕ} {F : Equiv.Perm (Cube n)}, F ^ 3 = 1 → MC ⇑(Equiv.symm F) ≤ 2 * MC ⇑F ∧ Tclean F ≤ 6 * MC ⇑F
uniform_three : ∀ (n : ℕ),
  uniformPerm n ^ 3 = 1 ∧
    MC ⇑(Equiv.symm (uniformPerm n)) ≤ 2 * MC ⇑(uniformPerm n) ∧ Tclean (uniformPerm n) ≤ 6 * MC ⇑(uniformPerm n)
@flat_same : ∀ {n : ℕ} {U W : RhoFloor.Track80.Bank n},
  W ≤ RhoFloor.Track80.flat U 1 → ∀ {x y : Cube n}, RhoFloor.Track80.Same U x y → RhoFloor.Track80.Same W x y
@observable_bound : ∀ {n m : ℕ} {U W D : RhoFloor.Track80.Bank n} {F : Cube n → Cube m},
  Function.Surjective F →
    1 ≤ U → W ≤ RhoFloor.Track80.flat U 1 → Disjoint 1 D → D ≤ aff (coords F) ⊓ W → dim D + 1 ≤ dim U
@stitch : ∀ {n m : ℕ} {U W D : RhoFloor.Track80.Bank n} {F : Cube n → Cube m},
  U ≤ RhoFloor.Track80.A n →
    U ≤ W →
      W ≤ RhoFloor.Track80.flat U 1 →
        aff (coords F) ≤ RhoFloor.Track80.A n ⊔ W →
          D ≤ W →
            aff (coords F) ⊔ W = aff (coords F) ⊔ D →
              ∀ (R : RhoFloor.Track80.Signal n →ₗ[B] ↥(aff (coords F)) × ↥D),
                (∀ (y : ↥(aff (coords F))) (d : ↥D), R (↑y + ↑d) = (y, d)) →
                  ∀ {x z : Cube n},
                    RhoFloor.Track80.Same (aff (coords F) ⊓ W) x z →
                      (F fun i => ↑(R (RhoFloor.Track80.X i)).1 x + ↑(R (RhoFloor.Track80.X i)).2 z) = F x
@lift_aff : ∀ {n m : ℕ} {F : Cube n → Cube m} {p : RhoFloor.Track80.Signal n},
  p ∈ aff (coords F) → ∃ a ∈ RhoFloor.Track80.A m, a ∘ F = p
@lift_code : ∀ {n : ℕ} {D : RhoFloor.Track80.Bank n} {p : RhoFloor.Track80.Signal n},
  p ∈ D → ∃ a ∈ lin RhoFloor.Track80.X, a ∘ encode D = p
@glue_core : ∀ {n m : ℕ} {U W D : RhoFloor.Track80.Bank n} {F : Cube n → Cube m},
  U ≤ RhoFloor.Track80.A n →
    U ≤ W →
      W ≤ RhoFloor.Track80.flat U 1 →
        aff (coords F) ≤ RhoFloor.Track80.A n ⊔ W →
          D ≤ W →
            aff (coords F) ⊔ W = aff (coords F) ⊔ D →
              Disjoint (aff (coords F)) D →
                ∀ {E : RhoFloor.Track80.Bank n},
                  1 ⊔ E = aff (coords F) ⊓ W → ∃ G, SectionOf F G ∧ Factor G (dim E) (dim D)
@gold_derivative : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) (a : K)
  (x y z : Cube n),
  (RhoFloor.Track58.diff y) ((RhoFloor.Track58.diff x) ((trPower e 3) a)) z =
    (Algebra.trace B K) (a * (e x * e y ^ 2 + e x ^ 2 * e y))
@gold_quadratic : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) (a : K),
  (trPower e 3) a ∈ RhoFloor.Track58.RM (Word (Fin n)) 2
@gold_kernel : ∀ {n : ℕ} {K : Type} [inst : Field K] [Fintype K] [inst_2 : Algebra B K] (e : Cube n ≃ₗ[B] K) {a : K},
  a ≠ 0 → ∀ (x : Cube n), x ≠ 0 → (x ∈ (polar ((trPower e 3) a) (gold_quadratic e a)).ker ↔ a * e x ^ 3 = 1)
@gold_bias : ∀ {m : ℕ} {K : Type} [inst : Field K] [Fintype K] [inst_2 : Algebra B K] (e : Cube (2 * m + 1) ≃ₗ[B] K)
  {a : K}, a ≠ 0 → RhoFloor.Track58.bias 2 ((trPower e 3) a) = (1 / 2) ^ (2 * m)
@gold_bounds : ∀ {m : ℕ} {K : Type} [inst : Field K] [inst_1 : Fintype K] [inst_2 : Algebra B K],
  1 ≤ m →
    ∀ (e : Cube (2 * m + 1) ≃ₗ[B] K),
      (∀ (k : ℕ), Computes (⇑(goldPerm e)) k → 3 * m ≤ k) ∧
        ∀ (k : ℕ), Computes (⇑(Equiv.symm (goldPerm e))) k → 3 * m ≤ k
complement_exp : ∀ (m : ℕ), invExp m + ∑ i ∈ Finset.range m, 2 ^ (2 * i + 1) + 1 = 2 ^ (2 * m + 1)
@inv_high : ∀ {m : ℕ} {K : Type} [inst : Field K] [Fintype K] [inst_2 : Algebra B K] (e : Cube (2 * m + 1) ≃ₗ[B] K)
  {a : K}, a ≠ 0 → (trPower e (invExp m)) a ∉ vars (Fin (2 * m + 1)) ^ m
@gold_inverse_lower : ∀ {m k : ℕ} {K : Type} [inst : Field K] [inst_1 : Fintype K] [inst_2 : Algebra B K],
  1 ≤ m → ∀ (e : Cube (2 * m + 1) ≃ₗ[B] K), Computes (⇑(Equiv.symm (goldPerm e))) k → 3 * m ≤ k
@row_low : ∀ {m : ℕ} {f : Word (RingBits m)}, f ∈ inputs (2 * m + 1) ^ m → (rowDetect m) f = 0
@row_identity : ∀ {m : ℕ},
  1 ≤ m → ∀ (i j : RingIx m), (rowDetect m) (coords (rowBack m) (i + ↑m)) j = if j = i then 1 else 0
@row_exact : ∀ {m : ℕ}, 1 ≤ m → Exact (rowBack m) (3 * m)
@chi_exact : ∀ {m : ℕ}, 1 ≤ m → Exact (chi m) (2 * m + 1)
@odd_keccak : ∀ {m : ℕ},
  1 ≤ m →
    ⇑(chiPerm m) = chi m ∧
      Exact (chi m) (2 * m + 1) ∧ Exact (⇑(Equiv.symm (chiPerm m))) (3 * m) ∧ 2 * (3 * m) < 3 * (2 * m + 1)
@parity_many_forward : ∀ {s b : ℕ}, 1 ≤ b → ∀ (a : Fin s), Exact (copies b (parityMap a)) (b * s)
@test_square : ∀ {s b : ℕ} {a : Fin s} (p : RhoFloor.Track84.Row a b),
  testMany a false 0 p + testMany a false 1 p = testMany a true 0 p + testMany a true 1 p
@test_lane : ∀ {s b : ℕ} {a : Fin s} {G : (Fin b × Target s → B) → Word (Fin b × Domain a)},
  SectionOf (copies b (parityMap a)) G →
    ∀ (p q : RhoFloor.Track84.Row a b) (d : Bool) (c : B),
      lane (fun j => G (testMany a d c p) (q.1, j)) q.2.1 ↑q.2.2 =
        hole (if (d && decide (q.1 = p.1)) = true then ↑p.2.2 else a)
          (if q.2.1 = p.2.1 then if q.1 = p.1 then c else 0 else 0) ↑q.2.2
@parity_many_lower : ∀ {s b k : ℕ} {a : Fin s},
  2 ≤ s →
    1 ≤ b →
      ∀ {G : (Fin b × Target s → B) → Word (Fin b × Domain a)},
        SectionOf (copies b (parityMap a)) G → Computes G k → b * (2 * s - 2) ≤ k
@parity_many_exact : ∀ {s b : ℕ} (a : Fin s),
  3 ≤ s →
    1 ≤ b →
      Exact (copies b (parityMap a)) (b * s) ∧
        (∃ G, SectionOf (copies b (parityMap a)) G ∧ Computes G (b * (2 * s - 2))) ∧
          ∀ (G : (Fin b × Target s → B) → Word (Fin b × Domain a)),
            SectionOf (copies b (parityMap a)) G → ∀ (k : ℕ), Computes G k → b * (2 * s - 2) ≤ k
@mask_drop : ∀ {b n d : ℕ} (L h : Fin b → Word (Cube n)) (s : Finset (Fin b)),
  (∀ i ∈ s, L i ∈ lin (coords id)) →
    (∀ i ∉ s, h i = 0) →
      (∀ i ∈ s, L i * h i ∈ vars (Fin n) ^ d) → (∏ i ∈ s, L i) * ∑ i, h i ∈ vars (Fin n) ^ (d + s.card - 1)
@mask_ceiling : ∀ {b n r d e δ : ℕ} {C : Submodule B (Fin b → Cube r)},
  Distance C δ →
    2 ≤ r →
      ∀ (H : Fin b → Cube r → Word (Cube n)),
        (∀ (i : Fin b), H i 0 = 0) →
          (∀ x ∈ C, x ≠ 0 → Survives (∑ i, H i (x i)) d e) →
            (∀ x ∈ C,
                x ≠ 0 →
                  ∃ L,
                    (∀ (i : Fin b), x i ≠ 0 → L i ∈ lin (coords id)) ∧
                      (LinearIndependent B fun i => L ↑i) ∧
                        ∀ (i : Fin b), x i ≠ 0 → L i * H i (x i) ∈ vars (Fin n) ^ d) →
              e < δ ∧ Module.finrank B ↥C + d + e - 1 ≤ b * r + d
@split_trace : ∀ {I X : Type} {x y : Reg I X} {t : ℕ} {W : Space X} (p : RhoFloor.Track67.Path x y t W),
  ∀ k ≤ t, ∃ z, Reach x z k ∧ Reach z y (t - k)
@trace_degree : ∀ {I X : Type} {x y : Reg I X} {t : ℕ}, Reach x y t → aff y ≤ aff x ^ (t + 1)
@trace_separates : ∀ {I X : Type} {x y : Reg I X} {t : ℕ},
  Reach x y t → ∀ {u v : X}, (∀ (i : I), x i u = x i v) → ∀ (i : I), y i u = y i v
four_lower : ∀ (C : CleanToffoliCircuit 5), C.computes ⇑four → 5 ≤ C.toffolis
four_dirty : MC ⇑four = 3
four_clean : Tclean four = 5
@duo_cost : ∀ {I J L M : Type} {F : Word I → Word L} {G : Word J → Word M} {k j : ℕ},
  Computes F k → Computes G j → Computes (duo F G) (k + j)
@duo_exact : ∀ {I L : Type} {F : Word I → Word L} {r : ℕ} [Fintype I],
  0 < r → r ≤ cubicRank F → Computes F (r + 1) → Exact F (r + 1) ∧ Exact (duo F F) (2 * (r + 1))
chi5_pair : Exact (duo ⇑(Equiv.symm (chiPerm 2)) ⇑(Equiv.symm (chiPerm 2))) 12
cyclic_pair : SectionOf (cyclic 3) H3 ∧ Exact H3 4 ∧ Exact (duo H3 H3) 8
@lane_sum : ∀ {s : ℕ} {a : Fin s} (x : Word (Domain a)) (l : Bool), ∑ i, lane x l i = ∑ i, x (Sum.inl (l, i))
@agree_sum : ∀ {s : ℕ} (i : Fin s) {u v : Cube s}, ∑ j, u j = ∑ j, v j → (∀ (j : Fin s), j ≠ i → u j = v j) → u = v
@restore_lane : ∀ {s : ℕ} {a : Fin s} {y : Word (Target s)} {v : Bool → Cube s},
  (∀ (l : Bool), ∑ i, v l i = ∑ i, y (Sum.inl (l, i))) → ∀ (l : Bool), lane (restore a y v) l = v l
@lane_input : ∀ {s : ℕ} {a : Fin s} (l : Bool) (i : Fin s), (fun x => lane x l i) ∈ vars (Domain a)
@parity_forward : ∀ {s : ℕ} (a : Fin s), Computes (parityMap a) s
@charge_mem : ∀ {s : ℕ} (l : Bool), charge s l ∈ vars (Target s)
@supplied : ∀ {s : ℕ} {a : Fin s} (x : Word (Domain a)) (i : Fin s),
  checkBit i (parityMap a x) = 1 → ∀ (l : Bool), lane x l i = 1
@charge_at : ∀ {s : ℕ} {a : Fin s} (x : Word (Domain a)) (i : Fin s),
  (∀ (j : Fin s), j ≠ i → checkBit j (parityMap a x) = 1) →
    ∀ (l : Bool), charge s l (parityMap a x) = lane x l i + checkBit i (parityMap a x)
@routes_exist : ∀ {s : ℕ},
  1 ≤ s → ∃ P, Program (vars (Target s)) (2 * s - 2) P ∧ ∃ f, Routes s f ∧ ∀ (l : Bool) (i : Fin s), f l i ∈ P
@affine_three : ∀ {n : ℕ} {f : RhoFloor.Track80.Signal n},
  f ∈ RhoFloor.Track80.A n → ∀ (x y z : Cube n), f (x + y + z) = f x + f y + f z
@pieces : ∀ {n m s : ℕ} {F : Cube n → Cube m},
  Computes F s →
    ∃ I x C,
      Fintype.card I = 2 ^ s ∧
        (∀ (x : Cube n), ∃! i, x ∈ C i) ∧
          ∀ (i : I), ∀ x ∈ C i, ∀ y ∈ C i, ∀ z ∈ C i, x + y + z ∈ C i ∧ F (x + y + z) = F x + F y + F z
@large_piece : ∀ {n m s : ℕ} {F : Cube n → Cube m},
  Computes F s →
    Function.Surjective F →
      ∃ S y,
        m ≤ s + Module.finrank B ↥S ∧ ∀ (f : RhoFloor.Track80.Signal m), f ∘ F ∈ RhoFloor.Track80.A n → FlatOn S y f
@select_hit : ∀ {n : ℕ} {X : Type} {q : Fin n → Fin n → Word X} {g : Fin n → Word X} {x : X},
  (∃ i, g i x = 0) → ∃ i, g i x = 0 ∧ ∀ (j : Fin n), selectRow q g j x = q i j x
@select_cost : ∀ {n : ℕ} {X : Type} {S : Space X},
  2 ≤ n →
    1 ≤ S →
      ∀ (q : Fin n → Fin n → Word X) (g : Fin n → Word X),
        (∀ (i j : Fin n), q i j ∈ S) →
          (∀ (i : Fin n), q i i = 0) →
            (∀ (i : Fin n), g i ∈ S) →
              (∀ (x : X), (∀ (i : Fin n), g i x ≠ 0) → ∀ (i j : Fin n), q i j x = 0) →
                ∃ P, Program S (n - 1 + n * (n - 1)) P ∧ ∀ (j : Fin n), selectRow q g j ∈ P
@polar_diagonal : ∀ {n : ℕ} (i : Fin n), polarEntry i i = 0
@flag_zero : ∀ {n : ℕ} (i : Fin n) (y : Word (Cube n)), rowFlag i y = 0 ↔ ∃ j, polarEntry i j y = 1
@pivot_live : ∀ {n : ℕ} {y : Word (Cube n)},
  (∃ i j, polarEntry i j y = 1) →
    ∃ i k,
      polarEntry i k y = 1 ∧
        (∀ (j : Fin n), pivotA n j y = polarEntry i j y) ∧ ∀ (j : Fin n), pivotB n j y = polarEntry k j y
@pivot_dead : ∀ {n : ℕ} {y : Word (Cube n)},
  (¬∃ i j, polarEntry i j y = 1) → (∀ (i j : Fin n), polarEntry i j y = 0) ∧ ∀ (j : Fin n), pivotA n j y = 0
exp_arith : ∀ (m : ℕ), 3 * invExp m + 1 = 2 ^ (2 * m + 2)
@exp_inverse : ∀ {m : ℕ} {K : Type} [inst : Field K] [inst_1 : Fintype K],
  Fintype.card K = 2 ^ (2 * m + 1) → ∀ (x : K), (x ^ 3) ^ invExp m = x
@tr_outputs : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) (d : ℕ),
  (trPower e d).range ≤ aff (coords fun x => e.symm (e x ^ d))
@tr_step : ∀ {n d : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] {f : Cube n → K},
  TrLow f d → ∀ (u : Cube n → K), (∀ (x y : Cube n), u (x + y) = u x + u y) → TrLow (fun x => f x * u x) (d + 1)
@tr_pow_step : ∀ {n d : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) {b : ℕ},
  TrLow (fun x => e x ^ b) d → ∀ (j : ℕ), TrLow (fun x => e x ^ (b + 2 ^ j)) (d + 1)
@tr_inv_degree : ∀ {n : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra B K] (e : Cube n ≃ₗ[B] K) (m : ℕ),
  (trPower e (invExp m)).range ≤ vars (Fin n) ^ (m + 1)
@plain_base : ∀ {I J K : Type} {e : Side I J K}, Regular e → vars K ≤ plain e
@one_low : ∀ {I J K : Type} {e : Side I J K} [Fintype K] {P : Space (Word K)} {k : ℕ},
  Regular e → Program (vars K) k P → P ≠ vars K → dim (vars K) + 1 ≤ dim (P ⊓ low e)
@add_low : ∀ {I J K : Type} {e : Side I J K} {f : SignalOn K} [Fintype K] {P : Space (Word K)} {k : ℕ},
  Regular e → Program (vars K) k P → P ≠ vars K → f ∉ P → f ∈ low e → dim (vars K) + 2 ≤ dim (plus P f ⊓ low e)
@two_low : ∀ {I J K : Type} {e : Side I J K} [Fintype I] [Fintype J] [Fintype K] {P : Space (Word K)} {k : ℕ},
  Regular e →
    Program (vars K) k P →
      P ≤ separated e →
        ¬P ≤ plain e →
          ¬P ≤ plain (reverseSide e) →
            dim (vars K) + 2 ≤ dim (P ⊓ low e) ∨ ∃ a ∈ vars K, ∃ b ∈ vars K, P = plus (vars K) (a * b)
@separated_prefix : ∀ {I J K : Type} {e : Side I J K} [Fintype I] [Fintype J] [Fintype K] {P : Space (Word K)} {k : ℕ},
  Regular e →
    Program (vars K) k P →
      ¬P ≤ Submodule.comap (here e) (vars I ^ 2) →
        ¬P ≤ Submodule.comap (here (reverseSide e)) (vars J ^ 2) →
          dim (vars K) + 2 ≤ dim (P ⊓ low e) ∨ dim (vars K) + 1 ≤ dim (P ⊓ low e) ∧ ¬P ≤ separated e
test_image : ∀ (x : Cube 4), ∃ u, cyclic 3 u = testInput x
@forced_quartic : ∀ {G : PairBits (Fin 3) 3 → PairBits (Fin 3) 3},
  SectionOf (cyclic 3) G →
    ∀ (x : Cube 4),
      dataBit (G (testInput x)) 0 + dataBit (G (testInput x)) 1 = x 0 * x 3 + x 1 * x 2 * x 3 + x 0 * x 1 * x 2 * x 3
@no_cubic_section : ∀ {G : PairBits (Fin 3) 3 → PairBits (Fin 3) 3},
  SectionOf (cyclic 3) G → ¬aff (coords G) ≤ vars (Fin 3 ⊕ Fin 3) ^ 3
@increment : ∀ {I J K : Type} {e : Side I J K} {L : Type} [Fintype K] [Fintype I] {U V : Space (Word K)},
  U ≤ V →
    U ≤ Submodule.comap (here e) (vars I ^ 2) →
      ∀ (F : Word I → Word L), (∀ (i : L), ∃ f ∈ V, (here e) f = coords F i) → dim U + cubicRank F ≤ dim V
@rank_witness : ∀ {I L R : Type} [Fintype I] [inst : Fintype R] [inst_1 : DecidableEq R] (F : Word I → Word L)
  (D : SignalOn I →ₗ[B] Word R),
  (∀ f ∈ vars I ^ 2, D f = 0) →
    (∀ (i : R), ∃ f ∈ aff (coords F), ∀ (j : R), D f j = if j = i then 1 else 0) → Fintype.card R ≤ cubicRank F
@constant_aff : ∀ {I : Type} (c : B), (fun x => c) ∈ vars I
@pure_left : ∀ {I L : Type} (F : Word I → Word L) (J : Type),
  leftOut F J ≤ separated (across I J) ⊓ Submodule.comap (here (reverseSide (across I J))) (vars J ^ 2)
@pure_right : ∀ {J M : Type} (G : Word J → Word M) (I : Type), rightOut G I ≤ separated (across I J)
@duo_lower : ∀ {I J L M : Type} [Fintype I] [Fintype J] {F : Word I → Word L} {G : Word J → Word M},
  0 < cubicRank F → 0 < cubicRank G → ∀ {k : ℕ}, Computes (duo F G) k → cubicRank F + cubicRank G + 2 ≤ k
sl2_table : ∀ (a b c d u v : B),
  (a + b + c) * (d + u + v) ≠ a * d + b * u + c * v →
    (a + c) * (u + v) + (b + c) * (d + v) = 1 ∧ c * v = (a * d + c * v) * (b * u + c * v)
@sl2_invariance : ∀ {I J K : Type} {e : Side I J K} {a b : SignalOn K} [Fintype J],
  (∀ (x : Word I), slice (reverseSide e) a x ∈ vars J) →
    (∀ (x : Word I), slice (reverseSide e) b x ∈ vars J) →
      a * b ∈ separated e → (here (reverseSide e)) (a * b) ∉ vars J → (here e) (a * b) ∈ vars I ^ 2
@flipped : ∀ {I J K : Type} {e : Side I J K} {p : SignalOn K}, p ∈ low (reverseSide e) → p ∈ low e
@quadratic_low : ∀ {I J K : Type} {e : Side I J K}, Regular e → vars K ^ 2 ≤ low e
@gate_low : ∀ {I J K : Type} {e : Side I J K} {a b : SignalOn K} [Fintype J],
  a ∈ separated e →
    b ∈ separated e →
      a * b ∈ separated e →
        (here (reverseSide e)) a ∈ vars J →
          (here (reverseSide e)) b ∈ vars J → (here (reverseSide e)) (a * b) ∉ vars J → a * b ∈ low e
@flip_factor : ∀ {I J K : Type} {e : Side I J K} {a b c : SignalOn K},
  Regular e →
    a ∈ vars K →
      b ∈ vars K → (here (reverseSide e)) (a * b) ∉ vars J → a * b * c ∈ Unmixed e → (here e) (a * b * c) ∈ vars I ^ 2
@second_low : ∀ {I J K : Type} {e : Side I J K} {a b f g : SignalOn K},
  Regular e →
    a ∈ vars K →
      b ∈ vars K →
        (here e) (a * b) ∉ vars I →
          (here (reverseSide e)) (a * b) ∉ vars J →
            f ∈ plus (vars K) (a * b) → g ∈ plus (vars K) (a * b) → f * g ∈ separated e → f * g ∈ low e
@relabel_cost : ∀ {I : Type} {n k : ℕ} (e : Fin n ≃ I) {F : Equiv.Perm (Word I)},
  Computes (⇑F) k → MC ⇑(((shuffle e).trans F).trans (shuffle e).symm) ≤ k
@cliff_family : ∀ {m t : ℕ},
  2 ≤ t →
    t < m →
      ∃ F G,
        m ≤ MC ⇑F ∧
          MC ⇑F ≤ m + t - 2 ∧
            2 * m - 2 * t - gap m t ≤ MC ⇑(Equiv.symm F) ∧
              MC ⇑(Equiv.symm F) ≤ 2 * m + t - 4 ∧ MC ⇑(Equiv.symm F) ≤ Tclean F ∧ Dirty F G (m + 2 * (t - 2))
cliff64 : ∃ F G,
  MC ⇑F ≤ 68 ∧ 105 ≤ MC ⇑(Equiv.symm F) ∧ 3 * MC ⇑F < 2 * MC ⇑(Equiv.symm F) ∧ 105 ≤ Tclean F ∧ Dirty F G 72
@cliff_limit : ∀ {m t N : ℕ},
  1 ≤ N →
    4 * N ≤ t →
      m = 2 * t * t →
        ∃ F G,
          m ≤ MC ⇑F ∧
            (2 * N - 1) * MC ⇑F ≤ N * MC ⇑(Equiv.symm F) ∧
              N * MC ⇑(Equiv.symm F) ≤ (2 * N + 1) * MC ⇑F ∧
                Dirty F G (m + 2 * (t - 2)) ∧ (2 * N - 1) * (m + 2 * (t - 2)) ≤ N * Tclean F
@uniform_batch_limit : ∀ {b s N : ℕ},
  1 ≤ N →
    3 ≤ s →
      2 * N ≤ s →
        1 ≤ b →
          ∀ (a : Fin s),
            Exact (copies b (parityMap a)) (b * s) ∧
              ∀ (G : (Fin b × Target s → B) → Word (Fin b × Domain a)),
                SectionOf (copies b (parityMap a)) G → ∀ (k : ℕ), Computes G k → (2 * N - 1) * (b * s) ≤ N * k
@scan_cost : ∀ {m : ℕ} [inst : NeZero m] {X : Type} {S : Space X} {c y : X → Cube m} (d : Fin m),
  (∀ (i : Fin m), coords c i ∈ S) →
    (∀ (i : Fin m), coords y i ∈ S) →
      ∀ (k : ℕ), ∃ P, Program S k P ∧ ∀ l ≤ k + 1, (fun x => RhoFloor.Track84.scan d (c x) (y x) l) ∈ P
@scan_correct : ∀ {m : ℕ} [inst : NeZero m] (d : Fin m) {c y x : Cube m},
  (∀ (i : Fin m), y i = x i + c i * x (i + d)) →
    ∀ (k : ℕ), (x 0 = 0 ∨ ∃ l, 0 < l ∧ l ≤ k ∧ c (-↑l * d) = 0) → RhoFloor.Track84.scan d c y k = x (-↑k * d)
@cycle_cost : ∀ {m : ℕ} [inst : NeZero m] {C : Type} {μ : Word C → Cube m} {k : ℕ},
  Computes μ k → Computes (cycleMap μ) (k + m) ∧ Computes (twoPass μ) (k + (2 * m - 2))
@twoPass_left : ∀ {m : ℕ} [inst : NeZero m] {C : Type} {μ : Word C → Cube m} {z : PairBits C m},
  (∃ i, μ (ctrl z) i = 0) → twoPass μ (cycleMap μ z) = z
@twoPass_section : ∀ {m : ℕ} [inst : NeZero m] {C : Type} (μ : Word C → Cube m), SectionOf (cycleMap μ) (twoPass μ)
@pivot_identity : ∀ {n : ℕ} (z : Word (Spec n)) (a b : Fin n),
  polarEntry a b (universal (recover (universal z))) = polarEntry a b (universal z)
@polar_shift : ∀ {n : ℕ} (z : Word (Spec n)) (x : Cube n) (i : Fin n),
  universal z (x + Pi.single i 1) =
    universal z x + universal z (Pi.single i 1) + universal z 0 + ∑ j, x j * polarEntry i j (universal z)
recovery_correct : ∀ (n : ℕ), SectionOf universal recover
@pivot_program : ∀ {n : ℕ},
  2 ≤ n →
    ∃ P,
      Program (vars (Cube n)) (n * (n - 2) + (n - 1 + n * (n - 1)) + (n - 1 + n * (n - 1))) P ∧
        ∀ (i : Fin n), pivotA n i ∈ P ∧ pivotB n i ∈ P
@universal_search : ∀ {n : ℕ},
  2 ≤ n → Exact universal ((n + 1).choose 2) ∧ SectionOf universal recover ∧ Computes recover (3 * n ^ 2 + n - 6)
@flip_regular : ∀ {I J K : Type} {e : Side I J K}, Regular e → Regular (reverseSide e)
@slice_aff : ∀ {I J K : Type} {e : Side I J K} {a : SignalOn K},
  Regular e → a ∈ vars K → ∀ (y : Word J), slice e a y ∈ vars I ∧ slice e a y + slice e a 0 ∈ 1
@difference_aff : ∀ {K : Type} {a : SignalOn K}, a ∈ vars K → ∀ (x y : Word K), a (x + y) = a x + a y + a 0
@affine_criterion : ∀ {K : Type} {a : SignalOn K} [Fintype K],
  (∀ (x y : Word K), a (x + y) = a x + a y + a 0) → a ∈ vars K
@quadratic_unmixed : ∀ {I J K : Type} {e : Side I J K}, Regular e → vars K ^ 2 ≤ Unmixed e
@marks_size : ∀ {m t : ℕ} (h : 2 ≤ t) (h' : t < m), (marks h h').card = t
@prev_mark : ∀ {m t : ℕ} (h : 2 ≤ t) (h' : t < m),
  ∀ i ∉ marks h h', ∃ b ∈ marks h h', b < i ∧ ↑i < ↑b + gap m t ∧ ∀ j ∈ marks h h', j ≤ b ∨ i ≤ j
@dist_after : ∀ {m : ℕ} {b i : Fin m}, b < i → distance b i = m - ↑i + ↑b
@dist_between : ∀ {m : ℕ} {b i j : Fin m}, b < i → (distance b i < distance b j ↔ b < j ∧ j < i)
@exposed_size : ∀ {m : ℕ} {M : Finset (Fin m)} {b i : Fin m}, m - M.card - (↑i - ↑b - 1) ≤ (exposed M b i).card
@operand_space : ∀ {n s : ℕ} {P : RhoFloor.Track80.Bank n},
  Program (RhoFloor.Track80.A n) s P →
    ∃ U W,
      1 ≤ U ∧
        U ≤ RhoFloor.Track80.A n ∧
          U ≤ W ∧
            W ≤ P ∧ W ≤ RhoFloor.Track80.flat U 1 ∧ P ≤ RhoFloor.Track80.A n ⊔ W ∧ dim U ≤ 2 * s + 1 ∧ dim W ≤ 3 * s + 1
@relative_complement : ∀ {n : ℕ} (Y W : RhoFloor.Track80.Bank n),
  ∃ D ≤ W, Disjoint Y D ∧ Y ⊔ W = Y ⊔ D ∧ dim D + dim (Y ⊓ W) = dim W
@retract_sum : ∀ {n : ℕ} {Y D : RhoFloor.Track80.Bank n}, Disjoint Y D → ∃ R, ∀ (y : ↥Y) (d : ↥D), R (↑y + ↑d) = (y, d)
@evaluate_aff : ∀ {n : ℕ} (φ : RhoFloor.Track80.Signal n →ₗ[B] B),
  φ 1 = 1 → ∀ {a : RhoFloor.Track80.Signal n}, a ∈ RhoFloor.Track80.A n → (a fun i => φ (RhoFloor.Track80.X i)) = φ a
@encode_same : ∀ {n : ℕ} {D : RhoFloor.Track80.Bank n} {x y : Cube n},
  encode D x = encode D y → RhoFloor.Track80.Same D x y
@full_code : ∀ {n m : ℕ} {D : RhoFloor.Track80.Bank n} {F : Cube n → Cube m},
  Function.Surjective F → Disjoint 1 D → D ≤ aff (coords F) → Function.Surjective (encode D)
@split_synthesis : ∀ {n k : ℕ} (H : Cube n → Cube k), ∀ j ≤ n, Computes H (2 ^ (n - j) + (k + 1) * 2 ^ j)
@section_synthesis : ∀ {n m s : ℕ} {F : Cube n → Cube m},
  Computes F s → ∃ G, SectionOf F G ∧ ∀ j ≤ 3 * s, Computes G (2 ^ (3 * s - j) + (3 * s + 1) * 2 ^ j)
triangle_size : ∀ (n : ℕ), Fintype.card (Triangle n) = (n + 1).choose 2
@inner_point : ∀ {n : ℕ} (u : Cube n) (i : Fin n), innerBits u (Pi.single i 1) = u i
@inner_origin : ∀ {n : ℕ} (u : Cube n), innerBits u 0 = 0
@inner_add : ∀ {n : ℕ} (u x y : Cube n), innerBits u (x + y) = innerBits u x + innerBits u y
@polar_expand : ∀ {n : ℕ} (z : Word (Spec n)) (i j : Fin n),
  polarEntry i j (universal z) = wedge (fun i => z (Sum.inr (Sum.inl i))) (fun i => z (Sum.inr (Sum.inr i))) i j
@symmetric_sum : ∀ {n : ℕ} {X : Type} {S : Space X} (a b : Fin n → Word X),
  (∀ (i : Fin n), a i * b i ∈ S) →
    (∀ (i j : Fin n), a i * b j + a j * b i ∈ S) → ∀ (s : Finset (Fin n)), (∑ i ∈ s, a i) * ∑ i ∈ s, b i ∈ S
universal_upper : ∀ (n : ℕ), Computes universal ((n + 1).choose 2)
@read_at : ∀ {n : ℕ} (p : Triangle n) (u v : Cube n),
  readPair p (writeUV u v) = if (↑p).1 = (↑p).2 then u (↑p).1 * v (↑p).1 else wedge u v (↑p).1 (↑p).2
@read_triangle : ∀ {n : ℕ} (p q : Triangle n),
  readPair p (writeUV (Pi.single (↑q).1 1) (Pi.single (↑q).2 1)) = if q = p then 1 else 0
@universal_exact : ∀ {n : ℕ}, 2 ≤ n → Exact universal ((n + 1).choose 2)
@RhoFloor.Track84.dist_zero : ∀ {m : ℕ} [NeZero m] (b j : Fin m), distance b j = 0 ↔ j = b
@dist_inj : ∀ {m : ℕ} [NeZero m] (b : Fin m), Function.Injective (distance b)
@dist_next : ∀ {m : ℕ} [inst : NeZero m] {b j : Fin m}, j ≠ b → distance b (j + 1) + 1 = distance b j
@cycle_solve : ∀ {m : ℕ} [inst : NeZero m] (c : Cube m) {b : Fin m},
  c b = 0 → Function.Bijective fun x i => x i + c i * x (i + 1)
@forced_eq : ∀ {m : ℕ} [inst : NeZero m] {C : Type} {μ : Word C → Cube m} {G : PairBits C m → PairBits C m},
  SectionOf (cycleMap μ) G →
    ∀ (z : PairBits C m) (b : Fin m),
      μ (ctrl z) b = 0 → ∀ (i : Fin m), dataBit (G z) i = dataBit z i + μ (ctrl z) i * dataBit (G z) (i + 1)
@cycle_witness : ∀ {m : ℕ} [inst : NeZero m] {I C : Type} [Fintype C] [Fintype I] [Nonempty I] [inst_4 : DecidableEq I]
  {μ : Word C → Cube m} {G : PairBits C m → PairBits C m} {d : ℕ},
  SectionOf (cycleMap μ) G →
    ∀ (v b : I → Fin m),
      Function.Injective v →
        ∀ (s : I → Finset (Fin m)),
          (∀ (i : I), v i ∈ s i) →
            (∀ (i : I), d < (s i).card) →
              (∀ (i : I), ∀ j ∈ s i, j ≠ b i ∧ distance (b i) j ≤ distance (b i) (v i)) →
                ∀ (u : (i : I) → Word (Option ↥(s i)) → Word C),
                  (∀ (i : I) (j : C), coords (u i) j ∈ vars (Option ↥(s i))) →
                    (∀ (i : I) (z : Word (Option ↥(s i))), μ (u i z) = pin (b i) (v i) (s i) z) →
                      ∃ D,
                        (∀ f ∈ vars (C ⊕ Fin m) ^ (d + 1), D f = 0) ∧
                          ∀ (i : I), ∃ f ∈ aff (coords G), ∀ (j : I), D f j = if j = i then 1 else 0
@cycle_lower : ∀ {m : ℕ} [inst : NeZero m] {I C : Type} [Fintype C] [inst_2 : Fintype I] [Nonempty I] [DecidableEq I]
  {μ : Word C → Cube m} {G : PairBits C m → PairBits C m} {d k : ℕ},
  SectionOf (cycleMap μ) G →
    Computes G k →
      ∀ (v b : I → Fin m),
        Function.Injective v →
          ∀ (s : I → Finset (Fin m)),
            (∀ (i : I), v i ∈ s i) →
              (∀ (i : I), d < (s i).card) →
                (∀ (i : I), ∀ j ∈ s i, j ≠ b i ∧ distance (b i) j ≤ distance (b i) (v i)) →
                  ∀ (u : (i : I) → Word (Option ↥(s i)) → Word C),
                    (∀ (i : I) (j : C), coords (u i) j ∈ vars (Option ↥(s i))) →
                      (∀ (i : I) (z : Word (Option ↥(s i))), μ (u i z) = pin (b i) (v i) (s i) z) →
                        Fintype.card I + d ≤ k
```
