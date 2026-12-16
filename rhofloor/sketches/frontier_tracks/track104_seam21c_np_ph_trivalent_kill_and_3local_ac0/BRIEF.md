# Track 104 · Seam 21C

The entry point is `RhoFloor.Track104.track104_master_capstone` in
[Track104.lean](../../../RhoFloor/Frontier/Track104.lean). Its 172 conjuncts are the theorem
types below, in proof order. The proof term is a tree of conjunction introductions whose
leaves are the named constants themselves. Import the entry module directly.

| Question | Main declarations | Scope |
| --- | --- | --- |
| Can witness multiplicity obstruct signed polynomial volume? | `simultaneous`, `ring_support`, `np_network`, `ph_network`, `cost_polynomial` | Nonuniform lists at each exterior length. Fixed alternation depth. Signed integer contractions specialize to every commutative ring. |
| Why are three probes and degree two necessary? | `decoded_triples`, `forest_forcing`, `optimal_locality`, `optimal_degree`, `mc_lower` | Positive stretch and coverage of every key in the prescribed inverse image of a linear decoder. |
| Which keys have preimages? | `rr_fill`, `thin_mask`, `compiled_cover`, `corruption`, `ac_cover` | Supplied evaluation spaces. Covers both a shared error budget and up to ρ additional edits to the circuit table. |
| Which key is missed? | `cube_root_regime`, `tower_hole`, `hole_example`, `hole_circuit` | Zero checks, two disjoint majorities and six zero columns. An ordinary circuit needs at most 10m + 5 new binary gates with constants available. |
| What transfers to general lower bounds? | `score_contract`, `sparse_obstruction`, `screening_transfer` | YES requires some word of score zero. NO requires every score to be at least one half. A uniform hard-hitting short list remains an open hypothesis. |

[Proof and interfaces](PROOF_DRAFT.md) explains the finite models, the two referee
clarifications and the connection to the [frozen report](../../blueprints/seam_21c_np_trivalent_escape_and_avoidable_selector/SEAM_REPORT.md).
[Verification record](TRACK104_LEAN_STATUS.md) gives reproduction instructions and actual
stdout. The algebraic geometry, uniform machine implementations and earlier tracks'
simulation results enter at the interfaces described there.

## Signature convention

The following block prints the constant and its full type at width 120. The audit also
pins explicit elaborated types and kernel expression representations, since notation can
hide coercions. The block excludes the enclosing conjunction to avoid duplicating it.

### Verbatim stdout

```text
@RhoFloor.Track104.add_three : ∀ {X : Type} {C : ℕ → Set (RhoFloor.Track104.Wire X) → Prop}
  {P : Set (RhoFloor.Track104.Wire X)} {s : ℕ},
  RhoFloor.Track104.Gates C →
    C s P →
      ∀ (a b c : RhoFloor.Track104.Wire X),
        a ∈ P →
          b ∈ P →
            c ∈ P →
              ∃ Q u v,
                C (s + 5) Q ∧
                  P ⊆ Q ∧
                    u ∈ Q ∧ v ∈ Q ∧ ∀ (x : X), (a x).toNat + (b x).toNat + (c x).toNat = (u x).toNat + 2 * (v x).toNat
@RhoFloor.Track104.pair_scan : ∀ {X : Type} {C : ℕ → Set (RhoFloor.Track104.Wire X) → Prop}
  {P : Set (RhoFloor.Track104.Wire X)} {s : ℕ},
  RhoFloor.Track104.Gates C →
    C s P →
      ∀ (L : List (RhoFloor.Track104.Wire X)),
        (∀ a ∈ L, a ∈ P) →
          (fun x => false) ∈ P →
            ∀ c ∈ P,
              ∃ Q M,
                C (s + 5 * M.length) Q ∧
                  P ⊆ Q ∧
                    (∀ a ∈ M, a ∈ Q) ∧
                      M.length = (L.length + 1) / 2 ∧
                        ∀ (x : X), RhoFloor.Track104.ones M x = (RhoFloor.Track104.ones L x + (c x).toNat) / 2
@RhoFloor.Track104.threshold_circuit : ∀ {X : Type} {C : ℕ → Set (RhoFloor.Track104.Wire X) → Prop}
  {P : Set (RhoFloor.Track104.Wire X)} {s : ℕ},
  RhoFloor.Track104.Gates C →
    C s P →
      ∀ (L : List (RhoFloor.Track104.Wire X)),
        (∀ a ∈ L, a ∈ P) →
          (∀ (b : Bool), (fun x => b) ∈ P) →
            ∀ (t : ℕ),
              ∃ r Q,
                C (s + r) Q ∧ r ≤ 10 * (L.length - 1) ∧ P ⊆ Q ∧ (fun x => decide (t ≤ RhoFloor.Track104.ones L x)) ∈ Q
@RhoFloor.Track104.hole_circuit : ∀ {X : Type} {C : ℕ → Set (RhoFloor.Track104.Wire X) → Prop}
  {P : Set (RhoFloor.Track104.Wire X)} {s : ℕ},
  RhoFloor.Track104.Gates C →
    C s P →
      (∀ (b : Bool), (fun x => b) ∈ P) →
        ∀ (m : ℕ) (L R : List (RhoFloor.Track104.Wire X)),
          L.length + R.length ≤ m →
            (∀ a ∈ L, a ∈ P) →
              (∀ a ∈ R, a ∈ P) →
                ∀ (i j k : RhoFloor.Track104.Wire X),
                  i ∈ P →
                    j ∈ P → k ∈ P → ∃ r Q, C (s + r) Q ∧ r ≤ 10 * m + 5 ∧ RhoFloor.Track104.explicitBit L R i j k ∈ Q
@RhoFloor.Track104.parity_error : ∀ {n a : ℕ} (v : RhoFloor.Track104.Bits n),
  2 ^ a * {r | RhoFloor.Track104.miss v r}.card ≤ Fintype.card (Fin a → RhoFloor.Track104.Bits n)
@RhoFloor.Track104.true_input : ∀ {n a : ℕ} (r : Fin a → RhoFloor.Track104.Bits n) (v : RhoFloor.Track104.Bits n),
  ¬RhoFloor.Track104.miss v r → RhoFloor.Track104.zeroPoly r v = if v = 0 then 1 else 0
@RhoFloor.Track104.parity_degree : ∀ {n a : ℕ} {V : Type} [inst : AddCommGroup V] (r : Fin a → RhoFloor.Track104.Bits n)
  (h : ℕ) (v : V → RhoFloor.Track104.Bits n),
  (∀ (i : Fin n), RhoFloor.Track104.Degree (a ^ h) fun x => v x i) →
    RhoFloor.Track104.Degree (a ^ (h + 1)) fun x => RhoFloor.Track104.zeroPoly r (v x)
@RhoFloor.Track104.first_error : ∀ {n a : ℕ} {X J : Type} [inst : Fintype J]
  (trueWords : X → J → RhoFloor.Track104.Bits n) (truth : X → RhoFloor.Track104.Bit)
  (approx : (Fin a → RhoFloor.Track104.Bits n) → X → RhoFloor.Track104.Bit),
  (∀ (r : Fin a → RhoFloor.Track104.Bits n) (x : X),
      (∀ (j : J), ¬RhoFloor.Track104.miss (trueWords x j) r) → approx r x = truth x) →
    65536 * Fintype.card J ≤ 2 ^ a →
      ∀ (x : X), 65536 * {r | approx r x ≠ truth x}.card ≤ Fintype.card (Fin a → RhoFloor.Track104.Bits n)
@RhoFloor.Track104.fix_coins : ∀ {X R : Type} [inst : Fintype R] [Nonempty R] (D : Finset X) (wrong : R → X → Prop),
  (∀ (x : X), 65536 * {r | wrong r x}.card ≤ Fintype.card R) → ∃ r, 65536 * {x ∈ D | wrong r x}.card ≤ D.card
@RhoFloor.Track104.corruption : ∀ {X : Type} [inst : Fintype X] {R : Type} [inst_1 : Fintype R] [Nonempty R] {ρ : ℕ},
  Fintype.card X = 65536 * ρ →
    ∀ (truth y : X → RhoFloor.Track104.Bit) (approx : R → X → RhoFloor.Track104.Bit),
      (∀ (x : X), 65536 * {r | approx r x ≠ truth x}.card ≤ Fintype.card R) →
        RhoFloor.Track104.distance y truth ≤ ρ →
          ∃ r,
            65536 * {x | y x = truth x ∧ approx r x ≠ truth x}.card ≤ 65536 * ρ - RhoFloor.Track104.distance y truth ∧
              RhoFloor.Track104.distance y (approx r) ≤ if RhoFloor.Track104.distance y truth = 0 then ρ else 2 * ρ - 1
@RhoFloor.Track104.row_charge : ∀ {X : Type} [inst : Fintype X] {Y : Type} [inst_1 : Fintype Y]
  (f g : X → Y → RhoFloor.Track104.Bit),
  RhoFloor.Track104.distance f g ≤ RhoFloor.Track104.distance (Function.uncurry f) (Function.uncurry g)
@RhoFloor.Track104.errors_paid : ∀ {X : Type} [inst : Fintype X] {ρ : ℕ} (f g y : X → RhoFloor.Track104.Bit),
  RhoFloor.Track104.distance y f + RhoFloor.Track104.distance f g ≤ ρ → RhoFloor.Track104.distance y g ≤ ρ
@RhoFloor.Track104.scalar_degree : ∀ {R : Type} [inst : Field R] {k : ℕ} [CharZero R] (P : Polynomial R),
  Polynomial.eval 0 P = 0 → (∀ (i : Fin (2 ^ k)), Polynomial.eval (↑↑i + 1) P = 1) → 2 ^ k ≤ P.natDegree
@RhoFloor.Track104.mask_lower : ∀ {X J : Type} (S : Finset X) (M : Finset J) (test : J → X → Prop),
  (∀ T ⊆ S, T.Nonempty → ∃ i ∈ M, {x ∈ T | test i x}.card = 1) → S.card ≤ M.card
RhoFloor.Track104.support_rank_exact : ∀ (R : Type) [inst : Field R] (k : ℕ),
  have B := Finset.univ.erase ∅;
  B.card = 2 ^ k - 1 ∧
    (LinearIndependent R fun s => RhoFloor.Track104.supportRow R ↑s) ∧ RhoFloor.Track104.supportRow R ∅ = 0
@RhoFloor.Track104.count_factor : ∀ {k : ℕ} (R : Type) [inst : Field R] (s t : Finset (Fin k)),
  (↑(s ∩ t).card = ∑ i, (if i ∈ s then 1 else 0) * if i ∈ t then 1 else 0) ∧
    LinearIndependent R fun i u => if i ∈ u then 1 else 0
@RhoFloor.Track104.rectangle_bound : ∀ {k : ℕ} {J : Type} [inst : Fintype J] (A B : J → Fin k → Prop),
  (∀ (i j : Fin k), (∃ t, A t i ∧ B t j) ↔ i = j) → k ≤ Fintype.card J
@RhoFloor.Track104.semiring_split : ∀ {k : ℕ} (S : Finset (Fin k)),
  (S.Nonempty ↔ ∃ i, i ∈ S) ∧ (S.Nonempty ↔ ∃ i, (if i ∈ S then 0 else 1) = 0) ∧ 2 = 0 ∧ 2 ≠ 1
RhoFloor.Track104.entropy_ceiling : ∀ (r d t n : ℝ),
  0 < d → r ≤ d * t * n → r * √(Real.log r) / d ≤ t * n * √(Real.log r)
@RhoFloor.Track104.missing_variable : ∀ {R : Type} [inst : Field R] {X : Type} [inst_1 : Fintype X] (i : X)
  (f : Finset X → R), (∀ (s : Finset X), f (insert i s) = f s) → ∑ s, (-1) ^ s.card * f s = 0
@RhoFloor.Track104.or_degree : ∀ {R : Type} [inst : Field R] {X J : Type} [Fintype X] [Nonempty X] [inst_3 : Fintype J]
  (f : J → Finset X → R),
  (∀ (s : Finset X), ∑ j, f j s = if s = ∅ then 0 else 1) → ∃ j, ∀ (i : X), ∃ s, f j (insert i s) ≠ f j s
RhoFloor.Track104.coefficient_count : ∀ (n k : ℕ),
  (RhoFloor.Track104.smallSets n k).card = ∑ i ∈ Finset.range (k + 1), n.choose i
RhoFloor.Track104.central_upper : ∀ (r : ℕ), (r + 1) * r.centralBinom ^ 2 ≤ (4 ^ r) ^ 2
RhoFloor.Track104.odd_layers : ∀ (r i : ℕ), (2 * r + 1).choose i ≤ 2 * r.centralBinom
RhoFloor.Track104.strip : ∀ (r t : ℕ), (32 * t) ^ 2 ≤ r → 32 * t * r.centralBinom < 4 ^ r
RhoFloor.Track104.majority_tail : ∀ (r d : ℕ),
  (32 * (d + 1)) ^ 2 ≤ r →
    have k := (2 * r - d) / 2;
    k + k + d < 2 * r + 1 ∧ 15 * 2 ^ (2 * r + 1) < 32 * (RhoFloor.Track104.smallSets (2 * r + 1) k).card
RhoFloor.Track104.low_rate : ∀ (r d : ℕ),
  (32 * (d + 1)) ^ 2 ≤ r → 32 * (8 * (RhoFloor.Track104.smallSets (2 * r + 1) d).card) ≤ 8 * 2 ^ (2 * r + 1)
@RhoFloor.Track104.basis_complete : ∀ {n k : ℕ} (f : RhoFloor.Track104.Bits n → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree k f → ∃ c, RhoFloor.Track104.evaluate (RhoFloor.Track104.smallSets n k) c = f
RhoFloor.Track104.cube_root_regime : ∀ (j d : ℕ),
  16384 ≤ d →
    d ^ 3 ≤ 4 * j + 15 →
      have r := j + 3;
      have k := (2 * r - d) / 2;
      2 * (2 * r + 1) ≤ 4 * j + 15 ∧
        k + k + d < 2 * r + 1 ∧
          15 * 2 ^ (2 * r + 1) < 32 * (RhoFloor.Track104.smallSets (2 * r + 1) k).card ∧
            32 * (8 * (RhoFloor.Track104.smallSets (4 * j + 15) d).card) ≤ 8 * 2 ^ (4 * j + 15)
@RhoFloor.Track104.degree_restrict : ∀ {X Y : Type} [inst : AddCommGroup X] [inst_1 : AddCommGroup Y]
  {f : X → RhoFloor.Track104.Bit} {d : ℕ},
  RhoFloor.Track104.Degree d f →
    ∀ (u : Y → X), (∀ (v : Y), ∃ w, ∀ (y : Y), u (y + v) = u y + w) → RhoFloor.Track104.Degree d fun y => f (u y)
@RhoFloor.Track104.deterministic_hole : ∀ {I : Type} [inst : Fintype I] {n k d : ℕ}
  (E : RhoFloor.Track104.Blocks n ≃ RhoFloor.Track104.Row I),
  n % 2 = 1 →
    k + k + d < n →
      15 * 2 ^ n < 32 * (RhoFloor.Track104.smallSets n k).card →
        ∀ (P : RhoFloor.Track104.Table I),
          (∀ (i : Fin 8), RhoFloor.Track104.Degree d fun t => P (E t) i) →
            ∀ (c : I → RhoFloor.Track104.Byte),
              16 * {i | c i = 0}.card ≤ 5 * Fintype.card I →
                ∀ (v : RhoFloor.Track104.Table I) (z : RhoFloor.Track104.Row I → Fin 8 → RhoFloor.Track104.Post),
                  (∀ (x : RhoFloor.Track104.Row I) (i : Fin 8),
                      RhoFloor.Track104.checks (c x.1) x.2 (v x i) (P x i) (z x i) = 0) →
                    RhoFloor.Track104.readout P z ≠ RhoFloor.Track104.targetWord E
@RhoFloor.Track104.tower_hole : ∀ {I : Type} [inst : Fintype I] (j d : ℕ),
  16384 ≤ d →
    d ^ 3 ≤ 4 * j + 15 →
      ∀ (E : RhoFloor.Track104.Blocks (2 * (j + 3) + 1) ≃ RhoFloor.Track104.Row I) (P : RhoFloor.Track104.Table I),
        (∀ (i : Fin 8), RhoFloor.Track104.Degree d fun t => P (E t) i) →
          ∀ (c : I → RhoFloor.Track104.Byte),
            16 * {i | c i = 0}.card ≤ 5 * Fintype.card I →
              ∀ (v : RhoFloor.Track104.Table I) (z : RhoFloor.Track104.Row I → Fin 8 → RhoFloor.Track104.Post),
                (∀ (x : RhoFloor.Track104.Row I) (i : Fin 8),
                    RhoFloor.Track104.checks (c x.1) x.2 (v x i) (P x i) (z x i) = 0) →
                  RhoFloor.Track104.readout P z ≠ RhoFloor.Track104.targetWord E
RhoFloor.Track104.hole_example : ∃ E,
  ∀ (v : RhoFloor.Track104.Table (Fin 8)),
    ∃ z,
      (∀ (x : RhoFloor.Track104.Row (Fin 8)) (i : Fin 8), RhoFloor.Track104.checks 1 x.2 (v x i) 0 (z x i) = 0) ∧
        RhoFloor.Track104.readout 0 z ≠ RhoFloor.Track104.targetWord E
@RhoFloor.Track104.input_wire : ∀ {I J : Type} {n a m : ℕ} (row : RhoFloor.Track104.Bits m → RhoFloor.Track104.Row I)
  (words : RhoFloor.Track104.Addr I → J → RhoFloor.Track104.Bits n)
  (f : RhoFloor.Track104.Addr I → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Low row 1 f → RhoFloor.Track104.Approx row words 0 f fun x => f
@RhoFloor.Track104.xor_wire : ∀ {I J : Type} {n a m h : ℕ} (row : RhoFloor.Track104.Bits m → RhoFloor.Track104.Row I)
  (words : RhoFloor.Track104.Addr I → J → RhoFloor.Track104.Bits n)
  (f u : RhoFloor.Track104.Addr I → RhoFloor.Track104.Bit)
  (g v : RhoFloor.Track104.Bank a n → RhoFloor.Track104.Addr I → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Approx row words h f g →
    RhoFloor.Track104.Approx row words h u v →
      RhoFloor.Track104.Approx row words h (fun x => f x + u x) fun r x => g r x + v r x
@RhoFloor.Track104.raise_wire : ∀ {I J : Type} {n a m h d : ℕ}
  (row : RhoFloor.Track104.Bits m → RhoFloor.Track104.Row I)
  (words : RhoFloor.Track104.Addr I → J → RhoFloor.Track104.Bits n)
  (f : RhoFloor.Track104.Addr I → RhoFloor.Track104.Bit)
  (g : RhoFloor.Track104.Bank a n → RhoFloor.Track104.Addr I → RhoFloor.Track104.Bit),
  h ≤ d → 1 ≤ a → RhoFloor.Track104.Approx row words h f g → RhoFloor.Track104.Approx row words d f g
@RhoFloor.Track104.nor_wire : ∀ {I J : Type} {n a m h : ℕ} (row : RhoFloor.Track104.Bits m → RhoFloor.Track104.Row I)
  (words : RhoFloor.Track104.Addr I → J → RhoFloor.Track104.Bits n) (j : J)
  (g : RhoFloor.Track104.Bank a n → RhoFloor.Track104.Addr I → RhoFloor.Track104.Bits n),
  (∀ (i : Fin n), RhoFloor.Track104.Approx row words h (fun x => words x j i) fun r x => g r x i) →
    RhoFloor.Track104.Approx row words (h + 1) (fun x => if words x j = 0 then 1 else 0) fun r x =>
      RhoFloor.Track104.zeroPoly r (g r x)
@RhoFloor.Track104.ac_cover : ∀ {I J : Type} {n a m h d : ℕ} (row : RhoFloor.Track104.Bits m → RhoFloor.Track104.Row I)
  (words : RhoFloor.Track104.Addr I → J → RhoFloor.Track104.Bits n) [inst : Fintype I] [inst_1 : Fintype J] {U W : Type}
  [inst_2 : AddCommGroup U] [inst_3 : _root_.Module RhoFloor.Track104.Bit U] [Fintype U] [inst_5 : AddCommGroup W]
  [inst_6 : _root_.Module RhoFloor.Track104.Bit W] {ρ : ℕ},
  Fintype.card I = 32 * ρ →
    0 < ρ →
      ∀ (C : U →ₗ[RhoFloor.Track104.Bit] I → RhoFloor.Track104.Byte),
        RhoFloor.Track104.Fill C (2 * ρ) →
          ∀ (V : W →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Table I),
            RhoFloor.Track104.Fill V (5376 * ρ) →
              ∀ (shift : I → RhoFloor.Track104.Byte) (off dp y : RhoFloor.Track104.Table I)
                (e : RhoFloor.Track104.Row I → Fin 8 → RhoFloor.Track104.Post)
                (f : RhoFloor.Track104.Addr I → RhoFloor.Track104.Bit)
                (g : RhoFloor.Track104.Bank a n → RhoFloor.Track104.Addr I → RhoFloor.Track104.Bit),
                RhoFloor.Track104.Approx row words h f g →
                  65536 * Fintype.card J ≤ 2 ^ a →
                    a ^ h ≤ d →
                      RhoFloor.Track104.distance (Function.uncurry (y + RhoFloor.Track104.translation dp e)) f ≤ ρ →
                        ∃ P,
                          RhoFloor.Track104.Low row d (Function.uncurry P) ∧
                            ∃ u w z,
                              (∀ (x : RhoFloor.Track104.Row I) (i : Fin 8),
                                  RhoFloor.Track104.checks ((C u + shift) x.1) x.2 ((V w + off) x i) ((P + dp) x i)
                                      (z x i) =
                                    e x i) ∧
                                RhoFloor.Track104.readout (P + dp) z = y
RhoFloor.Track104.depth_schedule : ∀ (s h t d : ℕ),
  s ≤ 2 ^ t →
    (16 + t) ^ h ≤ d →
      have a := Nat.clog 2 (65536 * max 1 s);
      65536 * s ≤ 2 ^ a ∧ a ^ h ≤ d
RhoFloor.Track104.budget_example : have ρ := 64;
have b := 8 * (1 + 19 + 171);
4096 * (b + 8 * (10 * ρ + 7424 * ρ)) ≤ 3845 * (65536 * ρ) ∧
  512 * (2 * ρ) + 257 * (30 * ρ) < 2 * (5376 * ρ) ∧ 65536 * 1 ≤ 2 ^ 16 ∧ 16 ^ 0 ≤ 2 ∧ 2 ^ 3 ≤ 19 ∧ 19 < 3 ^ 3
@RhoFloor.Track104.scan_exact : ∀ {n : ℕ} (b : RhoFloor.Track104.Bit) (f e : RhoFloor.Track104.Bits n),
  ∃! z, RhoFloor.Track104.scan b f z = e
@RhoFloor.Track104.scan_value : ∀ {n : ℕ} (b : RhoFloor.Track104.Bit) (f z : RhoFloor.Track104.Bits n),
  RhoFloor.Track104.lastBit b z = b + ∑ i, f i + ∑ i, RhoFloor.Track104.scan b f z i
@RhoFloor.Track104.wire_linear : ∀ {n : ℕ} (L : Module.Dual RhoFloor.Track104.Bit (RhoFloor.Track104.Bits n))
  (b : RhoFloor.Track104.Bit) (x e : RhoFloor.Track104.Bits n),
  ∃ z,
    RhoFloor.Track104.scan b (fun i => x i * L (Pi.single i 1)) z = e ∧
      RhoFloor.Track104.lastBit b z = b + L x + ∑ i, e i
RhoFloor.Track104.product_surjective : ∀ (c mask : RhoFloor.Track104.Byte) (v p : RhoFloor.Track104.Bit),
  Function.Surjective (RhoFloor.Track104.checks c mask v p)
RhoFloor.Track104.post_value : ∀ (c mask : RhoFloor.Track104.Byte) (v p dp : RhoFloor.Track104.Bit)
  (z : RhoFloor.Track104.Post),
  RhoFloor.Track104.lastBit (p + dp) z.2 -
      (dp + RhoFloor.Track104.offset (RhoFloor.Track104.checks c mask v (p + dp) z)) =
    p + if RhoFloor.Track104.dot c mask = 0 then v else 0
@RhoFloor.Track104.translation_linear : ∀ {I : Type} (e f : RhoFloor.Track104.Row I → Fin 8 → RhoFloor.Track104.Post)
  (p q : RhoFloor.Track104.Table I) (a : RhoFloor.Track104.Bit),
  RhoFloor.Track104.translation (p + q) (e + f) =
      RhoFloor.Track104.translation p e + RhoFloor.Track104.translation q f ∧
    RhoFloor.Track104.translation (a • p) (a • e) = a • RhoFloor.Track104.translation p e
@RhoFloor.Track104.compiled_cover : ∀ {I U W : Type} [inst : Fintype I] [inst_1 : AddCommGroup U]
  [inst_2 : _root_.Module RhoFloor.Track104.Bit U] [Fintype U] [inst_4 : AddCommGroup W]
  [inst_5 : _root_.Module RhoFloor.Track104.Bit W] {ρ : ℕ},
  Fintype.card I = 32 * ρ →
    ∀ (C : U →ₗ[RhoFloor.Track104.Bit] I → RhoFloor.Track104.Byte),
      RhoFloor.Track104.Fill C (2 * ρ) →
        ∀ (V : W →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Table I),
          RhoFloor.Track104.Fill V (5376 * ρ) →
            ∀ (shift : I → RhoFloor.Track104.Byte) (off dp P y : RhoFloor.Track104.Table I)
              (e : RhoFloor.Track104.Row I → Fin 8 → RhoFloor.Track104.Post),
              RhoFloor.Track104.distance (y + RhoFloor.Track104.translation dp e) P < 2 * ρ →
                ∃ u w z,
                  (∀ (x : RhoFloor.Track104.Row I) (i : Fin 8),
                      RhoFloor.Track104.checks ((C u + shift) x.1) x.2 ((V w + off) x i) ((P + dp) x i) (z x i) =
                        e x i) ∧
                    RhoFloor.Track104.readout (P + dp) z = y
@RhoFloor.Track104.zero_checks_hole : ∀ {I : Type} [inst : Fintype I] {H : ℕ} (P target : RhoFloor.Track104.Table I)
  (c : I → RhoFloor.Track104.Byte) (v : RhoFloor.Track104.Table I),
  H < RhoFloor.Track104.distance target P →
    128 * (Fintype.card I + {i | c i = 0}.card) ≤ H →
      ∀ (z : RhoFloor.Track104.Row I → Fin 8 → RhoFloor.Track104.Post),
        (∀ (x : RhoFloor.Track104.Row I) (i : Fin 8),
            RhoFloor.Track104.checks (c x.1) x.2 (v x i) (P x i) (z x i) = 0) →
          RhoFloor.Track104.readout P z ≠ target
@RhoFloor.Track104.check_degree : ∀ {S : Type} [inst : AddCommGroup S] (mul : Bool) (a b z : S → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree 1 a →
    RhoFloor.Track104.Degree 1 b →
      RhoFloor.Track104.Degree 1 z →
        RhoFloor.Track104.Degree 2 fun s => RhoFloor.Track104.checkGate mul (a s) (b s) (z s)
@RhoFloor.Track104.parity_fair : ∀ {n : ℕ} (x : RhoFloor.Track104.Bits n),
  x ≠ 0 → 2 * {y | RhoFloor.Track104.dot x y = 0}.card = 2 ^ n
@RhoFloor.Track104.mask_count : ∀ {I : Type} [inst : Fintype I] (c : I → RhoFloor.Track104.Byte),
  (RhoFloor.Track104.active c).card = 128 * (Fintype.card I + {i | c i = 0}.card)
@RhoFloor.Track104.rr_fill : ∀ {I U : Type} [Fintype I] [inst : AddCommGroup U]
  [inst_1 : _root_.Module RhoFloor.Track104.Bit U] [FiniteDimensional RhoFloor.Track104.Bit U]
  (C : U →ₗ[RhoFloor.Track104.Bit] I → RhoFloor.Track104.Byte) (a g t : ℕ),
  t + 2 * g ≤ a + 1 →
    Module.finrank RhoFloor.Track104.Bit U = 8 * (a + 1 - g) →
      (∀ (A : Finset I),
          A.card + 2 * g ≤ a + 1 →
            Module.finrank RhoFloor.Track104.Bit ↥(LinearMap.pi fun i => LinearMap.proj ↑i ∘ₗ C).ker =
              8 * (a + 1 - A.card - g)) →
        RhoFloor.Track104.Fill C t
RhoFloor.Track104.tower_ledger : ∀ (j : ℕ),
  have R := 128 * 16 ^ j;
  have T := 256 * R;
  R ≤ 240 * 16 ^ j ∧ T ≤ 240 * 16 ^ (j + 2) ∧ T = 2 ^ (4 * j + 15) ∧ 8 * T = 2 ^ (4 * j + 18)
RhoFloor.Track104.repair_budget : ∀ (ρ g G b p : ℕ),
  0 < ρ →
    g ≤ 4 * ρ →
      G ≤ 1024 * ρ →
        b ≤ 2048 * ρ →
          have R := 32 * ρ;
          have T := 256 * R;
          have D := 5 * R / 16;
          have H := 21 * T / 32;
          have J := 29 * T / 32 - 1;
          have u := b + 8 * (D + J + 1);
          D - 1 - 2 * ρ = R / 4 - 1 ∧
            2 * g - 1 ≤ D - 1 - 2 * ρ ∧
              2 * ρ + 2 * g ≤ D ∧
                H + 2 * G ≤ J + 1 ∧
                  512 * (2 * ρ) + 257 * (R - 2 * ρ) < 2 * H ∧
                    4096 * u ≤ 3845 * (8 * T) ∧ p + u < p + 8 * T ∧ p + u + (8 * T - u - 1) + 1 = p + 8 * T
@RhoFloor.Track104.marginal : ∀ {I U : Type} [inst : Fintype I] [inst_1 : AddCommGroup U]
  [inst_2 : _root_.Module RhoFloor.Track104.Bit U] [inst_3 : Fintype U]
  (C : U →ₗ[RhoFloor.Track104.Bit] I → RhoFloor.Track104.Byte) (shift : I → RhoFloor.Track104.Byte) {t : ℕ},
  RhoFloor.Track104.Fill C t →
    ∀ (A : Finset I),
      A.card < t →
        ∀ i ∉ A,
          256 * {u ∈ RhoFloor.Track104.fiber C shift A | (C u + shift) i = 0}.card =
            (RhoFloor.Track104.fiber C shift A).card
@RhoFloor.Track104.thin_mask : ∀ {I U : Type} [inst : Fintype I] [inst_1 : AddCommGroup U]
  [inst_2 : _root_.Module RhoFloor.Track104.Bit U] [Fintype U]
  (C : U →ₗ[RhoFloor.Track104.Bit] I → RhoFloor.Track104.Byte) (shift : I → RhoFloor.Track104.Byte) {ρ : ℕ},
  Fintype.card I = 32 * ρ →
    RhoFloor.Track104.Fill C (2 * ρ) →
      ∀ (A : Finset I),
        A.card < 2 * ρ → ∃ u, (∀ i ∈ A, (C u + shift) i = 0) ∧ (RhoFloor.Track104.active (C u + shift)).card ≤ 5376 * ρ
@RhoFloor.Track104.shifted_payload : ∀ {I W : Type} [inst : Fintype I] [inst_1 : AddCommGroup W]
  [inst_2 : _root_.Module RhoFloor.Track104.Bit W] {H : ℕ}
  (V : W →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Row I → RhoFloor.Track104.Byte),
  RhoFloor.Track104.Fill V H →
    ∀ (c : I → RhoFloor.Track104.Byte) (off E : RhoFloor.Track104.Row I → RhoFloor.Track104.Byte),
      (RhoFloor.Track104.active c).card ≤ H →
        (∀ (x : RhoFloor.Track104.Row I), E x ≠ 0 → c x.1 = 0) →
          ∃ w,
            ∀ (x : RhoFloor.Track104.Row I), (if RhoFloor.Track104.dot (c x.1) x.2 = 0 then (V w + off) x else 0) = E x
@RhoFloor.Track104.all_syndromes : ∀ {I U W : Type} [inst : Fintype I] [inst_1 : AddCommGroup U]
  [inst_2 : _root_.Module RhoFloor.Track104.Bit U] [inst_3 : AddCommGroup W]
  [inst_4 : _root_.Module RhoFloor.Track104.Bit W] [Fintype U]
  (C : U →ₗ[RhoFloor.Track104.Bit] I → RhoFloor.Track104.Byte) (shift : I → RhoFloor.Track104.Byte) {ρ : ℕ},
  Fintype.card I = 32 * ρ →
    RhoFloor.Track104.Fill C (2 * ρ) →
      ∀ (V : W →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Table I),
        RhoFloor.Track104.Fill V (5376 * ρ) →
          ∀ (off τ P y : RhoFloor.Track104.Table I),
            RhoFloor.Track104.distance (y + τ) P < 2 * ρ →
              ∃ u w, RhoFloor.Track104.raw P (C u + shift) (V w + off) - τ = y
@RhoFloor.Track104.hole : ∀ {I : Type} [inst : Fintype I] {H : ℕ} (P target : RhoFloor.Track104.Table I)
  (c : I → RhoFloor.Track104.Byte) (v : RhoFloor.Track104.Table I),
  H < RhoFloor.Track104.distance target P →
    128 * (Fintype.card I + {i | c i = 0}.card) ≤ H → RhoFloor.Track104.raw P c v ≠ target
@RhoFloor.Track104.decode : ∀ {E T : Type} [inst : AddCommGroup E] [inst_1 : _root_.Module RhoFloor.Track104.Bit E]
  [inst_2 : AddCommGroup T] [inst_3 : _root_.Module RhoFloor.Track104.Bit T] (τ : E →ₗ[RhoFloor.Track104.Bit] T),
  ∃ π, Function.Surjective ⇑π ∧ ∀ (e : E) (y : T), π (e, y) = y + τ e
RhoFloor.Track104.shared_product : ∀ (mask c : RhoFloor.Track104.Byte) (v p dp eps : RhoFloor.Track104.Bit),
  p + dp + (v * v + ∑ i, mask i * (c i * v)) + eps - (dp + eps) = p + if RhoFloor.Track104.dot c mask = 0 then v else 0
RhoFloor.Track104.three_local : ∀ (mul : Bool) (a b e : RhoFloor.Track104.Bit),
  ∃! z, RhoFloor.Track104.checkGate mul a b z = e
RhoFloor.Track104.affine_chain : ∀ (n : ℕ) (f e : Fin n → RhoFloor.Track104.Bit) (bias : RhoFloor.Track104.Bit),
  ∃! z,
    z 0 = bias ∧
      (∀ (i : Fin n), RhoFloor.Track104.checkGate false (z i.castSucc) (f i) (z i.succ) = e i) ∧
        z (Fin.last n) = bias + ∑ i, f i + ∑ i, e i
@RhoFloor.Track104.degree_base : ∀ {V : Type} [inst : AddCommGroup V] (f : V → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree 0 f ↔ ∀ (x y : V), f x = f y
@RhoFloor.Track104.degree_step : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (f : V → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree (d + 1) f ↔ ∀ (v : V), RhoFloor.Track104.Degree d (RhoFloor.Track104.derivBit f v)
@RhoFloor.Track104.degree_sum : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (f g : V → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree d f → RhoFloor.Track104.Degree d g → RhoFloor.Track104.Degree d fun x => f x + g x
@RhoFloor.Track104.degree_shift : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (f : V → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree d f → ∀ (w : V), RhoFloor.Track104.Degree d fun x => f (x + w)
@RhoFloor.Track104.degree_scale : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (c : RhoFloor.Track104.Bit)
  (f : V → RhoFloor.Track104.Bit), RhoFloor.Track104.Degree d f → RhoFloor.Track104.Degree d fun x => c * f x
@RhoFloor.Track104.degree_product : ∀ {V : Type} [inst : AddCommGroup V] (a b : ℕ) (f g : V → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree a f → RhoFloor.Track104.Degree b g → RhoFloor.Track104.Degree (a + b) fun x => f x * g x
@RhoFloor.Track104.degree_const : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (c : RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree d fun x => c
@RhoFloor.Track104.system_degree : ∀ {V : Type} [inst : AddCommGroup V] {I : Type} (s : Finset I) (d : ℕ)
  (g : I → V → RhoFloor.Track104.Bit),
  (∀ i ∈ s, RhoFloor.Track104.Degree d (g i)) → RhoFloor.Track104.Degree (s.card * d) fun x => ∏ i ∈ s, g i x
@RhoFloor.Track104.raise_degree : ∀ {V : Type} [inst : AddCommGroup V] {s t : ℕ} {f : V → RhoFloor.Track104.Bit},
  RhoFloor.Track104.Degree s f → s ≤ t → RhoFloor.Track104.Degree t f
@RhoFloor.Track104.sparse_add : ∀ {l : ℕ} (x y : RhoFloor.Track104.Bits l),
  RhoFloor.Track104.weight (x + y) ≤ RhoFloor.Track104.weight x + RhoFloor.Track104.weight y
@RhoFloor.Track104.ball_test : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track104.Bit V]
  {l : ℕ} (π : V →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits l),
  Function.Surjective ⇑π →
    ∀ (d : ℕ) (f : V → RhoFloor.Track104.Bit),
      RhoFloor.Track104.Degree d f → (∀ (x : V), RhoFloor.Track104.weight (π x) ≤ d → f x = 0) → ∀ (x : V), f x = 0
@RhoFloor.Track104.decoded_forms : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track104.Bit V]
  {l : ℕ} {Y : Type} [inst_2 : AddCommGroup Y] [inst_3 : _root_.Module RhoFloor.Track104.Bit Y]
  [FiniteDimensional RhoFloor.Track104.Bit Y] (π : V →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits l),
  Function.Surjective ⇑π →
    ∀ (M : V →ₗ[RhoFloor.Track104.Bit] Y) (x : V),
      ∃ v, RhoFloor.Track104.weight (π v) ≤ Module.finrank RhoFloor.Track104.Bit Y ∧ M v = M x
@RhoFloor.Track104.decoded_triples : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track104.Bit V] {l : ℕ} {S : Type}
  (π : V →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits l),
  Function.Surjective ⇑π →
    ∀ (G : S → V), (∀ (y : V), RhoFloor.Track104.weight (π y) ≤ 3 → ∃ x, G x = y) → RhoFloor.Track104.Prescribes G
@RhoFloor.Track104.linear_onto : ∀ {V W : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track104.Bit V]
  [inst_2 : AddCommGroup W] [inst_3 : _root_.Module RhoFloor.Track104.Bit W] (f : V →ₗ[RhoFloor.Track104.Bit] W),
  (∀ (L : Module.Dual RhoFloor.Track104.Bit W) (y : W), ∃ x, L (f x) = L y) → Function.Surjective ⇑f
@RhoFloor.Track104.chain : ∀ {I A : Type}
  (F : (I → RhoFloor.Track104.Bit) →ₗ[RhoFloor.Track104.Bit] A → RhoFloor.Track104.Bit) {u v w : Option I},
  RhoFloor.Track104.linked F u v → RhoFloor.Track104.linked F v w → RhoFloor.Track104.linked F u w
@RhoFloor.Track104.reverse_link : ∀ {I A : Type}
  (F : (I → RhoFloor.Track104.Bit) →ₗ[RhoFloor.Track104.Bit] A → RhoFloor.Track104.Bit) {u v : Option I},
  RhoFloor.Track104.linked F u v → RhoFloor.Track104.linked F v u
@RhoFloor.Track104.separated_vertices : ∀ {I : Type} {u v : Option I},
  (∀ (x : I → RhoFloor.Track104.Bit), RhoFloor.Track104.vertex x u - RhoFloor.Track104.vertex x v = 0) → u = v
@RhoFloor.Track104.agreement : ∀ {I A N : Type}
  (F : (I → RhoFloor.Track104.Bit) →ₗ[RhoFloor.Track104.Bit] A → RhoFloor.Track104.Bit)
  (G : (I → RhoFloor.Track104.Bit) → N → RhoFloor.Track104.Bit) (u : N → Bool → I)
  (req : N → Bool → RhoFloor.Track104.Bit) (rare : N → RhoFloor.Track104.Bit),
  (RhoFloor.Track104.Prescribes fun x => (F x, G x)) →
    RhoFloor.Track104.events G u req rare →
      ∀ (j k : N) (b c : Bool) {v : Option I},
        RhoFloor.Track104.linked F (some (u j b)) v →
          v = none ∨ v = some (u k c) → v = some (u j b) ∧ (v = some (u k c) → req j b = req k c)
@RhoFloor.Track104.private_leaf : ∀ {I A N : Type}
  (F : (I → RhoFloor.Track104.Bit) →ₗ[RhoFloor.Track104.Bit] A → RhoFloor.Track104.Bit)
  (G : (I → RhoFloor.Track104.Bit) → N → RhoFloor.Track104.Bit) (u : N → Bool → I)
  (req : N → Bool → RhoFloor.Track104.Bit) (rare : N → RhoFloor.Track104.Bit),
  (RhoFloor.Track104.Prescribes fun x => (F x, G x)) →
    RhoFloor.Track104.events G u req rare →
      ∀ (y : N → RhoFloor.Track104.Bit) (j : N), y j ≠ rare j → ∃ b, ¬∃ k c, y k = rare k ∧ u k c = u j b
@RhoFloor.Track104.forest_forcing : ∀ {I A N : Type}
  (F : (I → RhoFloor.Track104.Bit) →ₗ[RhoFloor.Track104.Bit] A → RhoFloor.Track104.Bit)
  (G : (I → RhoFloor.Track104.Bit) → N → RhoFloor.Track104.Bit) (u : N → Bool → I)
  (req : N → Bool → RhoFloor.Track104.Bit) (rare : N → RhoFloor.Track104.Bit),
  (∀ (i : A),
      ∃ a b, ∀ (x : I → RhoFloor.Track104.Bit), F x i = RhoFloor.Track104.vertex x a - RhoFloor.Track104.vertex x b) →
    (RhoFloor.Track104.Prescribes fun x => (F x, G x)) →
      RhoFloor.Track104.events G u req rare → Function.Surjective fun x => (F x, G x)
RhoFloor.Track104.local_dichotomy : ∀ (f : RhoFloor.Track104.Bit → RhoFloor.Track104.Bit → RhoFloor.Track104.Bit),
  (∃ a b c, ∀ (x y : RhoFloor.Track104.Bit), f x y = a * x + b * y + c) ∨
    ∃ r u v, ∀ (x y : RhoFloor.Track104.Bit), f x y = r ↔ x = u ∧ y = v
@RhoFloor.Track104.no_local_cover : ∀ {I A N : Type}
  (F : (I → RhoFloor.Track104.Bit) →ₗ[RhoFloor.Track104.Bit] A → RhoFloor.Track104.Bit)
  (G : (I → RhoFloor.Track104.Bit) → N → RhoFloor.Track104.Bit) (u : N → Bool → I)
  (req : N → Bool → RhoFloor.Track104.Bit) (rare : N → RhoFloor.Track104.Bit) [inst : Fintype I] [inst_1 : Fintype A]
  [inst_2 : Fintype N],
  (∀ (i : A),
      ∃ a b, ∀ (x : I → RhoFloor.Track104.Bit), F x i = RhoFloor.Track104.vertex x a - RhoFloor.Track104.vertex x b) →
    RhoFloor.Track104.events G u req rare →
      Fintype.card I < Fintype.card A + Fintype.card N → ¬RhoFloor.Track104.Prescribes fun x => (F x, G x)
RhoFloor.Track104.coordinate_triples : ∀ (x y z w : RhoFloor.Track104.Bit),
  (∃ a b c d e i, RhoFloor.Track104.pathMap a b c d e = (i, y, z, w)) ∧
    (∃ a b c d e i, RhoFloor.Track104.pathMap a b c d e = (x, i, z, w)) ∧
      (∃ a b c d e i, RhoFloor.Track104.pathMap a b c d e = (x, y, i, w)) ∧
        ∃ a b c d e i, RhoFloor.Track104.pathMap a b c d e = (x, y, z, i)
RhoFloor.Track104.linear_triple : (∀ (x y z : RhoFloor.Track104.Bit), ∃ a b c d, a + b = x ∧ c = y ∧ d = z) ∧
  ∀ (a b c d e : RhoFloor.Track104.Bit),
    have v := RhoFloor.Track104.pathMap a b c d e;
    (v.1 + v.2.1, v.2.2) ≠ (1, 1, 1)
@RhoFloor.Track104.ring_support : ∀ {I R : Type} [inst : Fintype I] [inst_1 : CommRing R] (P : Prop) (c : I → R),
  (P → ∃ i, c i = 1) → (¬P → ∀ (i : I), c i = 0) → (if P then 1 else 0) = 1 - ∏ i, (1 - c i)
RhoFloor.Track104.large_counts : ∀ (d : ℕ), 1 - (1 - ↑(d + 2)) * (1 - 1) = 1 ∧ 1 - (1 - ↑(d + 2)) * (1 - 1) = 1 ∧ 2 = 0
@RhoFloor.Track104.existential_net : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {n m s : ℕ} [inst : Fintype X],
  Fintype.card X ≤ 2 ^ n →
    (p fun x => 0) →
      ∀ (V : X × RhoFloor.Track104.Bits m → Prop),
        (RhoFloor.Track104.Net (RhoFloor.Track104.fresh p m) s fun x => RhoFloor.Track104.ind (V x)) →
          RhoFloor.Track104.Net p (RhoFloor.Track104.bill n m s) fun x => RhoFloor.Track104.ind (∃ w, V (x, w))
@RhoFloor.Track104.negate_net : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {s : ℕ} (V : X → Prop) (b : Bool),
  (RhoFloor.Track104.Net p s fun x => RhoFloor.Track104.ind (V x)) →
    RhoFloor.Track104.Net p (8 * s + 3) fun x => RhoFloor.Track104.ind (RhoFloor.Track104.flipP b (V x))
RhoFloor.Track104.cost_polynomial : ∀ (k : ℕ) (B : Polynomial ℕ),
  ∃ Q, ∀ (n : ℕ), Polynomial.eval n Q = RhoFloor.Track104.polyCost k (Polynomial.eval n B) n
@RhoFloor.Track104.hierarchy : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {n : ℕ} [inst : Fintype X] (k B : ℕ)
  (b : Bool) (V : X → Prop),
  RhoFloor.Track104.level k B b X p V →
    Fintype.card X ≤ 2 ^ n →
      (p fun x => 0) → RhoFloor.Track104.Net p (RhoFloor.Track104.polyCost k B n) fun x => RhoFloor.Track104.ind (V x)
@RhoFloor.Track104.universal_semantics : ∀ {X : Type} (V : X → Prop),
  RhoFloor.Track104.flipP true (∃ x, RhoFloor.Track104.flipP true (V x)) ↔ ∀ (x : X), V x
RhoFloor.Track104.alternating_example : (∀ (x : RhoFloor.Track104.Bit), ∃ y, x + y = 0) ∧
  (¬∃ y, ∀ (x : RhoFloor.Track104.Bit), x + y = 0) ∧
    ∑ b, (if b = 0 then 1 else -1) * RhoFloor.Track104.guardVal b 2 = -1
@RhoFloor.Track104.half_cube : ∀ {n : ℕ}, n % 2 = 1 → 2 * {x | 2 * RhoFloor.Track104.weight x < n}.card = 2 ^ n
@RhoFloor.Track104.majority_gap : ∀ {n d k : ℕ},
  n % 2 = 1 →
    k + k + d < n →
      15 * 2 ^ n < 32 * (RhoFloor.Track104.smallSets n k).card →
        ∀ (g : RhoFloor.Track104.Bits n → RhoFloor.Track104.Bit),
          RhoFloor.Track104.Degree d g →
            7 * 2 ^ n < 16 * RhoFloor.Track104.distance (fun x => RhoFloor.Track104.maj x + g x) 0
@RhoFloor.Track104.slices : ∀ {n d k : ℕ} {X Y : Type} [inst : Fintype X] [Fintype Y] [Nonempty Y]
  (E : RhoFloor.Track104.Bits n × Y ≃ X) (f : X → RhoFloor.Track104.Bit),
  (∀ (y : Y), RhoFloor.Track104.Degree d fun x => f (E (x, y)) - RhoFloor.Track104.maj x) →
    n % 2 = 1 →
      k + k + d < n →
        15 * 2 ^ n < 32 * (RhoFloor.Track104.smallSets n k).card →
          7 * Fintype.card X < 16 * RhoFloor.Track104.distance f 0
@RhoFloor.Track104.two_column_hole : ∀ {I : Type} [inst : Fintype I] (P Y : RhoFloor.Track104.Table I)
  (r s : RhoFloor.Track104.Row I → RhoFloor.Track104.Bit),
  (∀ (x : RhoFloor.Track104.Row I), r x = Y x 0 - P x 0) →
    (∀ (x : RhoFloor.Track104.Row I), s x = Y x 1 - P x 1) →
      7 * Fintype.card (RhoFloor.Track104.Row I) < 16 * RhoFloor.Track104.distance r 0 →
        7 * Fintype.card (RhoFloor.Track104.Row I) < 16 * RhoFloor.Track104.distance s 0 →
          7 * Fintype.card (RhoFloor.Track104.Row I) < 16 * RhoFloor.Track104.distance (r + s) 0 →
            ∀ (sel : I → RhoFloor.Track104.Byte),
              16 * {i | sel i = 0}.card ≤ 5 * Fintype.card I →
                ∀ (v : RhoFloor.Track104.Table I), RhoFloor.Track104.raw P sel v ≠ Y
RhoFloor.Track104.gap_witness : 15 * 2 ^ 1 < 32 * (RhoFloor.Track104.smallSets 1 0).card ∧
  ∀ (x : RhoFloor.Track104.Bit), 7 * 2 ^ 1 < 16 * RhoFloor.Track104.distance (fun z => RhoFloor.Track104.maj z + x) 0
RhoFloor.Track104.bits_card : ∀ (n : ℕ), Fintype.card (RhoFloor.Track104.Bits n) = 2 ^ n
@RhoFloor.Track104.uniform_fiber : ∀ {V W : Type} [inst : AddCommGroup V] [inst_1 : AddCommGroup W] [inst_2 : Fintype V]
  [inst_3 : Fintype W] (f : V → W),
  (∀ (a b : V), f (a + b) = f a + f b) →
    Function.Surjective f → ∀ (y : W), Fintype.card W * {x | f x = y}.card = Fintype.card V
@RhoFloor.Track104.affine_pair : ∀ {m k : ℕ} (x y : RhoFloor.Track104.Bits m),
  x ≠ y → Function.Surjective fun a => (RhoFloor.Track104.bucket x a, RhoFloor.Track104.bucket y a)
@RhoFloor.Track104.singleton_bound : ∀ {m k : ℕ} (S : Finset (RhoFloor.Track104.Bits m)),
  S.card * 2 ^ k * Fintype.card (RhoFloor.Track104.Hashes m k) ≤
    (2 ^ k) ^ 2 * {a | RhoFloor.Track104.hits S a = 1}.card +
      S.card * (S.card - 1) * Fintype.card (RhoFloor.Track104.Hashes m k)
@RhoFloor.Track104.eighth : ∀ {m k : ℕ} (S : Finset (RhoFloor.Track104.Bits m)),
  2 * S.card ≤ 2 ^ k →
    2 ^ k ≤ 4 * S.card → Fintype.card (RhoFloor.Track104.Hashes m k) ≤ 8 * {a | RhoFloor.Track104.hits S a = 1}.card
RhoFloor.Track104.miss_bound : ∀ (n : ℕ), 2 ^ n * 7 ^ (8 * (n + 1)) < 8 ^ (8 * (n + 1))
@RhoFloor.Track104.common_list : ∀ {X H : Type} [inst : Fintype X] [inst_1 : Fintype H] [Nonempty H] (n : ℕ),
  Fintype.card X ≤ 2 ^ n →
    ∀ (good : X → H → Prop), (∀ (x : X), Fintype.card H ≤ 8 * {h | good x h}.card) → ∃ L, ∀ (x : X), ∃ i, good x (L i)
@RhoFloor.Track104.simultaneous : ∀ {X : Type} [inst : Fintype X] {n m : ℕ},
  Fintype.card X ≤ 2 ^ n →
    ∀ (S : X → Finset (RhoFloor.Track104.Bits m)),
      ∃ L, ∀ (x : X), (S x).Nonempty → ∃ k i, RhoFloor.Track104.hits (S x) (L k i) = 1
@RhoFloor.Track104.cube_parity : ∀ {V : Type} [inst : AddCommGroup V] (n d : ℕ) (A : RhoFloor.Track104.Bits n → V),
  (∀ (x y : RhoFloor.Track104.Bits n), A (x + y) = A x + A y) →
    ∀ (f : V → RhoFloor.Track104.Bit), RhoFloor.Track104.Degree d f → d < n → ∑ x, f (A x) = 0
@RhoFloor.Track104.orthogonal_size : ∀ {I : Type} [inst : Fintype I]
  (W : Submodule RhoFloor.Track104.Bit (I → RhoFloor.Track104.Bit)),
  (∀ x ∈ W, ∀ y ∈ W, ∑ i, x i * y i = 0) → 2 * Module.finrank RhoFloor.Track104.Bit ↥W ≤ Fintype.card I
@RhoFloor.Track104.eval_degree : ∀ {n k : ℕ} (c : ↥(RhoFloor.Track104.smallSets n k) → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree k (RhoFloor.Track104.evaluate (RhoFloor.Track104.smallSets n k) c)
@RhoFloor.Track104.support_rank : ∀ {n d k : ℕ} (f : RhoFloor.Track104.Bits n → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree d f →
    k + k + d < n →
      have S := {x | f x = 1};
      2 * Module.finrank RhoFloor.Track104.Bit ↥(RhoFloor.Track104.restrictEval n k S).range ≤ S.card
@RhoFloor.Track104.majority_bound : ∀ {n d k : ℕ} (f : RhoFloor.Track104.Bits n → RhoFloor.Track104.Bit),
  RhoFloor.Track104.Degree d f →
    k + k + d < n →
      have B := {x | 2 * RhoFloor.Track104.weight x < n};
      have S := {x | f x = 1};
      2 * (RhoFloor.Track104.smallSets n k).card ≤ B.card + (B \ S).card + (S \ B).card
@RhoFloor.Track104.joint_distance : ∀ {X : Type} [inst : Fintype X] (r s : X → RhoFloor.Track104.Bit),
  7 * Fintype.card X < 16 * RhoFloor.Track104.distance r 0 →
    7 * Fintype.card X < 16 * RhoFloor.Track104.distance s 0 →
      7 * Fintype.card X < 16 * RhoFloor.Track104.distance (r + s) 0 →
        21 * Fintype.card X < 32 * {x | r x ≠ 0 ∨ s x ≠ 0}.card
RhoFloor.Track104.full_adder : ∀ (a b c : Bool),
  a.toNat + b.toNat + c.toNat = (a ^^ b ^^ c).toNat + 2 * (a && b || (a ^^ b) && c).toNat
RhoFloor.Track104.carry_bill : ∀ (m initial reductions final ripple compare : ℕ),
  initial ≤ m →
    reductions + final = initial →
      ripple ≤ m + 1 → compare ≤ m + 1 → 2 * (5 * reductions + 5 * ripple + 3 * compare) + 12 ≤ 26 * m + 28
RhoFloor.Track104.fiber_model : ∀ (shift : Fin 32 → RhoFloor.Track104.Byte)
  (off dp y : RhoFloor.Track104.Table (Fin 32)) (e : RhoFloor.Track104.Row (Fin 32) → Fin 8 → RhoFloor.Track104.Post),
  ∃ u w z,
    (∀ (x : RhoFloor.Track104.Row (Fin 32)) (i : Fin 8),
        RhoFloor.Track104.checks ((u + shift) x.1) x.2 ((w + off) x i)
            ((y + RhoFloor.Track104.translation dp e + dp) x i) (z x i) =
          e x i) ∧
      RhoFloor.Track104.readout (y + RhoFloor.Track104.translation dp e + dp) z = y
RhoFloor.Track104.rr_model : ∀ (I : Type) [inst : Fintype I] [Nonempty I],
  have C := LinearMap.id;
  have a := Fintype.card I - 1;
  Module.finrank RhoFloor.Track104.Bit (I → RhoFloor.Track104.Byte) = 8 * (a + 1 - 0) ∧
    RhoFloor.Track104.Fill C (Fintype.card I)
RhoFloor.Track104.shifted_control_example : RhoFloor.Track104.checkGate true 1 (1 + 1) 0 = 0 ∧
  0 + (1 + 1) * (1 + 1) = 0 ∧ 0 + (1 + 1) * (1 + 1) + 1 ≠ 0
RhoFloor.Track104.positive_stretch_model : have G := fun x i =>
  if i = 0 then x 0 * (1 - x 1) else if i = 1 then (1 - x 0) * x 1 else x 0 * x 1;
(∀ (y : RhoFloor.Track104.Bits 3), RhoFloor.Track104.weight y ≤ 1 → ∃ x, G x = y) ∧ ¬Function.Surjective G
RhoFloor.Track104.half_ball : ∀ (h p : ℕ), h ≤ 2 * p → 2 ^ h < (RhoFloor.Track104.smallSets (h + 1) (p + 1)).card
@RhoFloor.Track104.triangular : ∀ {n : ℕ} (B : Finset (Finset (Fin n))) (c : ↥B → RhoFloor.Track104.Bit),
  c ≠ 0 → ∃ x, RhoFloor.Track104.evaluate B c x ≠ 0
@RhoFloor.Track104.annihilator : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track104.Bit V]
  {n d : ℕ} {J : Type} [inst_2 : Fintype J] (M : V →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits n),
  Function.Surjective ⇑M →
    ∀ (points : J → RhoFloor.Track104.Bits n),
      Fintype.card J < (RhoFloor.Track104.smallSets n d).card →
        ∃ f, RhoFloor.Track104.Degree d f ∧ (∃ x, f x ≠ 0) ∧ ∀ (x : V) (j : J), M x = points j → f x = 0
@RhoFloor.Track104.projection : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track104.Bit V]
  {n : ℕ} [FiniteDimensional RhoFloor.Track104.Bit V],
  n ≤ Module.finrank RhoFloor.Track104.Bit V → ∃ L, Function.Surjective ⇑L
@RhoFloor.Track104.mc_lower : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track104.Bit V]
  {U : Type} [inst_2 : AddCommGroup U] [inst_3 : _root_.Module RhoFloor.Track104.Bit U]
  [FiniteDimensional RhoFloor.Track104.Bit U] [FiniteDimensional RhoFloor.Track104.Bit V] {p l k : ℕ}
  (R : U →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits (2 * p)) (A : U →ₗ[RhoFloor.Track104.Bit] V)
  (g : RhoFloor.Track104.Bits (2 * p) → V) (π : V →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits l),
  Function.Surjective ⇑π →
    Module.finrank RhoFloor.Track104.Bit U < Module.finrank RhoFloor.Track104.Bit V →
      (∀ (y : V), RhoFloor.Track104.weight (π y) ≤ k → ∃ x, A x + g (R x) = y) → k ≤ p
@RhoFloor.Track104.independent_forms : ∀ {S Y : Type} [inst : AddCommGroup Y]
  [inst_1 : _root_.Module RhoFloor.Track104.Bit Y] (G : S → Y),
  (∀ (V : Type) [inst_2 : AddCommGroup V] [inst_3 : _root_.Module RhoFloor.Track104.Bit V]
      [FiniteDimensional RhoFloor.Track104.Bit V],
      Module.finrank RhoFloor.Track104.Bit V ≤ 3 →
        ∀ (L : Y →ₗ[RhoFloor.Track104.Bit] V), Function.Surjective ⇑L → Function.Surjective (⇑L ∘ G)) →
    RhoFloor.Track104.Prescribes G
@RhoFloor.Track104.optimal_locality : ∀ {I A N : Type} {l : ℕ} [inst : Fintype I] [inst_1 : Fintype A]
  [inst_2 : Fintype N] (F : (I → RhoFloor.Track104.Bit) →ₗ[RhoFloor.Track104.Bit] A → RhoFloor.Track104.Bit)
  (G : (I → RhoFloor.Track104.Bit) → N → RhoFloor.Track104.Bit),
  (∀ (i : A),
      ∃ a b, ∀ (x : I → RhoFloor.Track104.Bit), F x i = RhoFloor.Track104.vertex x a - RhoFloor.Track104.vertex x b) →
    ∀ (u : N → Bool → I) (req : N → Bool → RhoFloor.Track104.Bit) (rare : N → RhoFloor.Track104.Bit),
      RhoFloor.Track104.events G u req rare →
        ∀ (bias : A → RhoFloor.Track104.Bit)
          (π : RhoFloor.Track104.Output A N →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits l),
          Function.Surjective ⇑π →
            (∀ (y : RhoFloor.Track104.Output A N), RhoFloor.Track104.weight (π y) ≤ 3 → ∃ x, (F x + bias, G x) = y) →
              Fintype.card A + Fintype.card N ≤ Fintype.card I
@RhoFloor.Track104.optimal_degree : ∀ {I A : Type} {l : ℕ} [inst : Fintype I] [inst_1 : Fintype A]
  (G : (I → RhoFloor.Track104.Bit) → A → RhoFloor.Track104.Bit),
  (∀ (j : A), RhoFloor.Track104.Degree 1 fun x => G x j) →
    ∀ (π : (A → RhoFloor.Track104.Bit) →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits l),
      Function.Surjective ⇑π →
        (∀ (y : A → RhoFloor.Track104.Bit), RhoFloor.Track104.weight (π y) ≤ 1 → ∃ x, G x = y) →
          Fintype.card A ≤ Fintype.card I
RhoFloor.Track104.sparse_examples : have π :=
  LinearMap.pi fun x =>
    LinearMap.proj false ∘ₗ
      LinearMap.fst RhoFloor.Track104.Bit (Bool → RhoFloor.Track104.Bit) (Bool → RhoFloor.Track104.Bit);
Function.Surjective ⇑π ∧ (RhoFloor.Track104.Prescribes fun x => x) ∧ ∃ x, π x = 0 ∧ x ≠ 0
@RhoFloor.Track104.circuit_restrict : ∀ {X Y : Type} {p : RhoFloor.Track104.Ports X} {q : RhoFloor.Track104.Ports Y}
  {s : ℕ} (u : Y → X),
  RhoFloor.Track104.Wiring p q u →
    ∀ (f : X → RhoFloor.Track104.Bit), RhoFloor.Track104.circuit s X p f → RhoFloor.Track104.circuit s Y q (f ∘ u)
@RhoFloor.Track104.restrict_padded : ∀ {s d N : ℕ} (h : d ≤ N) (f : RhoFloor.Track104.Bits d → RhoFloor.Track104.Bit),
  RhoFloor.Track104.circuit s (RhoFloor.Track104.Bits N) (RhoFloor.Track104.inputs N) (RhoFloor.Track104.padded h f) →
    RhoFloor.Track104.circuit s (RhoFloor.Track104.Bits d) (RhoFloor.Track104.inputs d) f
RhoFloor.Track104.screening_transfer : ∀ (d b make query : ℕ → ℕ) (fit : ∀ (n : ℕ), d n ≤ n)
  (U : (n : ℕ) → RhoFloor.Track104.Bits (b n) → RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit)
  (L : (n : ℕ) → List (RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit)) (c t a : ℕ),
  (∀ (n : ℕ), (L n).length ≤ 2 ^ (c * n)) →
    (∀ (n : ℕ), make n ≤ 2 ^ (t * n)) →
      (∀ (n : ℕ), query n ≤ 2 ^ (t * n)) →
        (∀ (n : ℕ), b n + 2 ^ d n * (RhoFloor.Track104.budget n + 1) ≤ (2 ^ d n + 1) ^ a) →
          (∀ (n : ℕ) (f : RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit),
              ∀ s ≤ RhoFloor.Track104.budget n,
                RhoFloor.Track104.circuit s (RhoFloor.Track104.Bits (d n)) (RhoFloor.Track104.inputs (d n)) f →
                  ∃ z, U n z = f) →
            (∀ (m : ℕ), ∃ n ≥ m, ∃ f ∈ L n, ¬∃ z, U n z = f) →
              ∃ language,
                (∀ (n : ℕ),
                    language n = RhoFloor.Track104.padded ⋯ (RhoFloor.Track104.screen (U n) (L n)) ∧
                      (L n).length * (make n + query n) ≤ 2 ^ ((c + t) * n + 1) ∧
                        b n + 2 ^ d n * (RhoFloor.Track104.budget n + 1) ≤ (2 ^ d n + 1) ^ a ∧
                          ∀ (f : RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit),
                            (∃ z, U n z = f) ↔ ∃ z, ∀ (x : RhoFloor.Track104.Bits (d n)), U n z x = f x) ∧
                  ∀ ε < 1 / 10,
                    ∀ (C : ℝ) (m : ℕ),
                      ∃ n ≥ m,
                        ∀ (s : ℕ),
                          RhoFloor.Track104.circuit s (RhoFloor.Track104.Bits n) (RhoFloor.Track104.inputs n)
                              (language n) →
                            RhoFloor.Track104.budget n < s ∧ C * ↑n ^ (1 + ε) < ↑s
RhoFloor.Track104.screened_gate : have L :=
  [RhoFloor.Track104.gateTable (0, 1, fun x1 x2 => x1 + x2), RhoFloor.Track104.gateTable (1, 1, fun x1 x2 => x1 * x2),
    RhoFloor.Track104.conjunction];
RhoFloor.Track104.screen RhoFloor.Track104.gateTable L = RhoFloor.Track104.conjunction ∧
  ∀ (z : RhoFloor.Track104.OneGate),
    RhoFloor.Track104.padded RhoFloor.Track104.screened_gate._proof_1 (RhoFloor.Track104.gateTable z) ≠
      RhoFloor.Track104.padded RhoFloor.Track104.screened_gate._proof_1 RhoFloor.Track104.conjunction
@RhoFloor.Track104.collision : ∀ {m p : ℕ} (x y : RhoFloor.Track104.Bits m),
  x ≠ y →
    2 ^ p * {a | RhoFloor.Track104.bucket x a = RhoFloor.Track104.bucket y a}.card =
      Fintype.card (RhoFloor.Track104.Hashes m p)
@RhoFloor.Track104.halve : ∀ {m p : ℕ} (S : Finset (RhoFloor.Track104.Bits m)),
  2 * S.card ≤ 2 ^ p → ∃ a, 2 * (RhoFloor.Track104.crowded S a).card ≤ S.card
@RhoFloor.Track104.singleton_part : ∀ {m p : ℕ} (S : Finset (RhoFloor.Track104.Bits m))
  (a : RhoFloor.Track104.Hashes m p),
  ∃ T,
    Disjoint (RhoFloor.Track104.crowded S a) T ∧
      RhoFloor.Track104.crowded S a ∪ T = S ∧ Set.InjOn (fun x => RhoFloor.Track104.bucket x a) ↑T
@RhoFloor.Track104.check_address : ∀ {X Y : Type} (S : Finset X) (f : X → Y),
  Set.InjOn f ↑S → ∃ table, ∀ (x : X), table (f x) = some x ↔ x ∈ S
@RhoFloor.Track104.split_readout : ∀ {U V : Type} [inst : Fintype U] [inst_1 : Fintype V]
  (T : U → V → RhoFloor.Track104.Bit) (x : U) (y : V),
  (∑ j, (if j = y then 1 else 0) * ∑ i, T i j * if i = x then 1 else 0) = T x y
RhoFloor.Track104.split_cost : ∀ (u v b Q : ℝ),
  0 < u → 0 ≤ v → 1 ≤ b → u * v = Q → Q * b ≤ 4 * u ^ 2 → u ^ 2 ≤ Q * b → u + v + b * v ≤ 9 * √(Q * b)
@RhoFloor.Track104.sparse_bill : ∀ {m : ℕ} (mc : Finset (RhoFloor.Track104.Bits m) → ℝ),
  mc ∅ = 0 →
    (∀ (S : Finset (RhoFloor.Track104.Bits m)) (p : ℕ) (a : RhoFloor.Track104.Hashes m p),
        2 ^ p < 4 * S.card → mc S ≤ mc (RhoFloor.Track104.crowded S a) + 40 * √(↑S.card * (↑m + 1)) + (↑m + 1)) →
      ∀ (t : ℕ) (S : Finset (RhoFloor.Track104.Bits m)),
        S.card < 2 ^ t → mc S ≤ 160 * √(↑S.card * (↑m + 1)) + ↑t * (↑m + 1)
RhoFloor.Track104.sparse_scale : ∀ (s l t k : ℝ),
  0 ≤ k * l → 0 ≤ s → 320 ^ 2 * (k * l) ≤ s ^ 2 → 2 * t * l ≤ s → 160 * √(k * l) + t * l ≤ s
@RhoFloor.Track104.sparse_obstruction : ∀ {m p : ℕ} {U V : Type} [inst : AddCommGroup U]
  [inst_1 : _root_.Module RhoFloor.Track104.Bit U] [FiniteDimensional RhoFloor.Track104.Bit U] [inst_3 : AddCommGroup V]
  [inst_4 : _root_.Module RhoFloor.Track104.Bit V] [FiniteDimensional RhoFloor.Track104.Bit V] (s t : ℕ),
  s ^ 2 / (320 ^ 2 * (m + 1)) < 2 ^ t →
    2 * t * (m + 1) ≤ s →
      ∀ (R : U →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits (2 * p)) (A : U →ₗ[RhoFloor.Track104.Bit] V)
        (g : RhoFloor.Track104.Bits (2 * p) → V) (π : V →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits (2 ^ m)),
        Function.Surjective ⇑π →
          Module.finrank RhoFloor.Track104.Bit U < Module.finrank RhoFloor.Track104.Bit V →
            ∀ (mc : Finset (RhoFloor.Track104.Bits m) → ℝ),
              mc ∅ = 0 →
                (∀ (S : Finset (RhoFloor.Track104.Bits m)) (r : ℕ) (a : RhoFloor.Track104.Hashes m r),
                    2 ^ r < 4 * S.card →
                      mc S ≤ mc (RhoFloor.Track104.crowded S a) + 40 * √(↑S.card * (↑m + 1)) + (↑m + 1)) →
                  ∀ (idx : Fin (2 ^ m) ≃ RhoFloor.Track104.Bits m),
                    (∀ (y : V), mc (Finset.image ⇑idx {i | π y i ≠ 0}) ≤ ↑s → ∃ x, A x + g (R x) = y) →
                      s ^ 2 / (320 ^ 2 * (m + 1)) ≤ p
RhoFloor.Track104.rules_net : RhoFloor.Track104.Rules fun x => RhoFloor.Track104.Net
@RhoFloor.Track104.rewire : ∀ {X Y : Type} {p : RhoFloor.Track104.Ports X} {q : RhoFloor.Track104.Ports Y} {s : ℕ}
  {f : X → ℤ},
  RhoFloor.Track104.Net p s f → ∀ (u : Y → X), RhoFloor.Track104.Wiring p q u → RhoFloor.Track104.Net q s (f ∘ u)
@RhoFloor.Track104.lift_net : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {m s : ℕ} {f : X → ℤ},
  RhoFloor.Track104.Net p s f → RhoFloor.Track104.Net (RhoFloor.Track104.fresh p m) s (f ∘ Prod.fst)
@RhoFloor.Track104.multiply_all : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {s : ℕ} {I : Type} (S : Finset I)
  (F : I → X → ℤ),
  (∃ a, p a) →
    (∀ i ∈ S, RhoFloor.Track104.Net p s (F i)) → RhoFloor.Track104.Net p (S.card * s + 1) fun x => ∏ i ∈ S, F i x
@RhoFloor.Track104.controlled_table : ∀ {X : Type} {p : RhoFloor.Track104.Ports X}
  {a b c r : X → RhoFloor.Track104.Bit},
  p a →
    p b →
      p c →
        p r →
          ∀ (T : RhoFloor.Track104.Bit → RhoFloor.Track104.Bit → RhoFloor.Track104.Bit → ℤ),
            (∀ (i j k : RhoFloor.Track104.Bit), RhoFloor.Track104.alphabet (T i j k)) →
              RhoFloor.Track104.Net p 8 fun x => RhoFloor.Track104.guardVal (r x) (T (a x) (b x) (c x))
@RhoFloor.Track104.control : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {s : ℕ} {f : X → ℤ},
  RhoFloor.Track104.Net p s f →
    ∀ {r : X → RhoFloor.Track104.Bit},
      p r → RhoFloor.Track104.Net p (8 * s) fun x => RhoFloor.Track104.guardVal (r x) (f x)
@RhoFloor.Track104.complement_net : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {s : ℕ} {f : X → ℤ},
  RhoFloor.Track104.Net p s f → RhoFloor.Track104.Net p (8 * s + 3) fun x => 1 - f x
RhoFloor.Track104.sum_bit : ∀ (F : RhoFloor.Track104.Bit → ℤ), ∑ w, F (w 0) = F 0 + F 1
@RhoFloor.Track104.affine_test : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {I : Type} (S : Finset I)
  (a : I → X → RhoFloor.Track104.Bit),
  (∀ (i : I), p (a i)) →
    ∀ (c : I → RhoFloor.Track104.Bit) (b : RhoFloor.Track104.Bit) (u : X → RhoFloor.Track104.Bit),
      p u → RhoFloor.Track104.Net p (3 * S.card + 1) fun x => if ∑ i ∈ S, c i * a i x + b = u x then 1 else 0
@RhoFloor.Track104.hash_test : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {m k : ℕ},
  (p fun x => 0) →
    ∀ (A : RhoFloor.Track104.Hashes m k),
      RhoFloor.Track104.Net (RhoFloor.Track104.fresh p m) (k * (3 * m + 1) + 1) fun x =>
        if RhoFloor.Track104.bucket x.2 A = 0 then 1 else 0
RhoFloor.Track104.copy_tree : ∀ (b : RhoFloor.Track104.Bit) (L : List RhoFloor.Track104.Bit),
  (List.foldr (fun c v => (if b = c then 1 else 0) * v) 1 L = 1 ↔ ∀ c ∈ L, c = b) ∧
    2 * (2 * (L.length + 2) - 3) = 3 * L.length + (L.length + 2)
@RhoFloor.Track104.volume : ∀ {I : Type} [inst : Fintype I] (n s : ℕ) (d : I → ℕ),
  ∑ i, d i ≤ 3 * s + n →
    Fintype.card I ≤ s + n → s + ∑ i, (d i - 2 + (2 * d i - 3) + if d i ≤ 1 then 3 else 0) ≤ 13 * s + 6 * n
@RhoFloor.Track104.score_contract : ∀ {W : Type} {yes : Prop} (score est : W → ℝ),
  RhoFloor.Track104.Gap yes score →
    (∀ (w : W), |score w - est w| ≤ 1 / 8) →
      (yes → ∃ w, score w = 0 ∧ est w < 1 / 4) ∧ (¬yes → ∀ (w : W), 1 / 2 ≤ score w ∧ 1 / 4 < est w)
RhoFloor.Track104.gap_model : (RhoFloor.Track104.Gap True fun w => if w = true then 0 else 1) ∧
  (RhoFloor.Track104.Gap False fun x => 1 / 2) ∧ ∃ w, (if w = true then 0 else 1) ≠ 0
RhoFloor.Track104.endpoint_mass : ∀ (B δ a b : ℝ), |a - b| ≤ 2 * B * δ → B * δ ≤ 1 / 16 → |a - b| ≤ 1 / 8
RhoFloor.Track104.distinct_clocks : ∀ (N u clocks : ℕ),
  2 ^ N ≤ clocks →
    ¬clocks < 2 ^ N ∧ 256909 * (u + 1) < 951301 * u + 256909 + 1 ∧ (0 < u → 256909 * (u + 1) < 951301 * u)
RhoFloor.Track104.table_length : ∀ (N s : ℕ),
  0 < s →
    have b := RhoFloor.Track104.descBits N s;
    have d := Nat.clog 2 (2 * b);
    2 * b ≤ 2 ^ d ∧ 2 ^ d < 4 * b
@RhoFloor.Track104.screened : ∀ {D T : Type} [inst : Zero T] (U : D → T) (L : List T),
  (∃ y ∈ L, ¬∃ d, U d = y) → RhoFloor.Track104.screen U L ∈ L ∧ ¬∃ d, U d = RhoFloor.Track104.screen U L
@RhoFloor.Track104.image_certificate : ∀ {D I : Type} (U : D → I → RhoFloor.Track104.Bit)
  (f : I → RhoFloor.Track104.Bit), (∃ d, U d = f) ↔ ∃ d, ∀ (i : I), U d i = f i
RhoFloor.Track104.oracle_clock : ∀ (c t N trials make query : ℕ),
  trials ≤ 2 ^ (c * N) → make ≤ 2 ^ (t * N) → query ≤ 2 ^ (t * N) → trials * (make + query) ≤ 2 ^ ((c + t) * N + 1)
@RhoFloor.Track104.pin_padding : ∀ {d N : ℕ} (h : d ≤ N) (f : RhoFloor.Track104.Bits d → RhoFloor.Track104.Bit)
  (x : RhoFloor.Track104.Bits d), (RhoFloor.Track104.padded h f fun i => if u : ↑i < d then x ⟨↑i, u⟩ else 0) = f x
RhoFloor.Track104.power_slack : ∀ (ε C : ℝ), ε < 1 / 10 → ∃ m, ∀ N ≥ m, C * ↑N ^ (1 + ε) ≤ ↑(RhoFloor.Track104.budget N)
RhoFloor.Track104.short_list : ∀ (d b : ℕ → ℕ) (fit : ∀ (n : ℕ), d n ≤ n)
  (U : (n : ℕ) → RhoFloor.Track104.Bits (b n) → RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit)
  (L : (n : ℕ) → List (RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit))
  (charged : (n : ℕ) → (RhoFloor.Track104.Bits n → RhoFloor.Track104.Bit) → ℕ),
  (∀ (n : ℕ) (f : RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit),
      charged (d n) f ≤ RhoFloor.Track104.budget n → ∃ z, U n z = f) →
    (∀ (n : ℕ) (f : RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit),
        charged (d n) f ≤ charged n (RhoFloor.Track104.padded ⋯ f)) →
      (∀ (m : ℕ), ∃ n ≥ m, ∃ f ∈ L n, ¬∃ z, U n z = f) →
        ∃ language,
          (∀ (n : ℕ), language n = RhoFloor.Track104.padded ⋯ (RhoFloor.Track104.screen (U n) (L n))) ∧
            ∀ ε < 1 / 10,
              ∀ (C : ℝ) (m : ℕ),
                ∃ n ≥ m,
                  RhoFloor.Track104.budget n < charged n (language n) ∧ C * ↑n ^ (1 + ε) < ↑(charged n (language n))
RhoFloor.Track104.finite_screen : have U := fun a x => a * x.1;
have hard := fun x => x.1 * x.2.1 * x.2.2;
RhoFloor.Track104.screen U [U 0, U 1, hard] = hard ∧ ¬∃ a, U a = hard
@RhoFloor.Track104.gate_step : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {s : ℕ} {a b : X → RhoFloor.Track104.Bit},
  p a →
    p b →
      ∀ (op : RhoFloor.Track104.Bit → RhoFloor.Track104.Bit → RhoFloor.Track104.Bit)
        (f : X × RhoFloor.Track104.Bits 1 → ℤ),
        RhoFloor.Track104.Net (RhoFloor.Track104.fresh p 1) s f →
          RhoFloor.Track104.Net p (s + 3) fun x => f (x, fun x_1 => op (a x) (b x))
@RhoFloor.Track104.unroll : ∀ {X : Type} {p : RhoFloor.Track104.Ports X} {s : ℕ} (f : X → RhoFloor.Track104.Bit),
  RhoFloor.Track104.circuit s X p f → RhoFloor.Track104.Net p (1 + 3 * s) fun x => RhoFloor.Track104.ind (f x = 1)
@RhoFloor.Track104.np_network : ∀ {s n m : ℕ}
  (f : RhoFloor.Track104.Bits n × RhoFloor.Track104.Bits m → RhoFloor.Track104.Bit),
  RhoFloor.Track104.circuit s (RhoFloor.Track104.Bits n × RhoFloor.Track104.Bits m)
      (RhoFloor.Track104.fresh (RhoFloor.Track104.inputs n) m) f →
    RhoFloor.Track104.Net (RhoFloor.Track104.inputs n) (RhoFloor.Track104.bill n m (1 + 3 * s)) fun x =>
      RhoFloor.Track104.ind (∃ w, f (x, w) = 1)
@RhoFloor.Track104.ph_network : ∀ {n : ℕ} (B k : ℕ) (b : Bool) (V : RhoFloor.Track104.Bits n → Prop),
  RhoFloor.Track104.level k B b (RhoFloor.Track104.Bits n) (RhoFloor.Track104.inputs n) V →
    RhoFloor.Track104.Net (RhoFloor.Track104.inputs n) (RhoFloor.Track104.polyCost k B n) fun x =>
      RhoFloor.Track104.ind (V x)
RhoFloor.Track104.ring_reduction : ∀ (R : Type) [inst : CommRing R] {I J : Type} [inst_1 : Fintype I]
  [inst_2 : Fintype J] (T : I → J → ℤ) (P : Prop),
  ∑ i, ∏ j, T i j = RhoFloor.Track104.ind P → ∑ i, ∏ j, ↑(T i j) = if P then 1 else 0
RhoFloor.Track104.alternating_matrix : ∃ V,
  RhoFloor.Track104.level 2 1 true (RhoFloor.Track104.Bits 1) (RhoFloor.Track104.inputs 1) V ∧
    V 0 ∧
      RhoFloor.Track104.Net (RhoFloor.Track104.inputs 1) (RhoFloor.Track104.polyCost 2 1 1) fun x =>
        RhoFloor.Track104.ind (V x)
```
