# Track 97 · Rectangular multiplication, ports and the clock gap

The entry point is [track97_master_capstone](../../../RhoFloor/Frontier/Track97.lean) in namespace `RhoFloor.Track97`. It packages 96 theorems as a conjunction with direct proof constants. [PROOF_DRAFT.md](PROOF_DRAFT.md) gives the argument, hypotheses and interpretation of the formulas. [TRACK97_LEAN_STATUS.md](TRACK97_LEAN_STATUS.md) records the scoped checks and exact output.

## What the results say

* For every fixed positive ε, **one fixed integer k works for all sufficiently large q, every binary matrix B, and every integer T ≥ qᵏ**. Under the rectangular rank and wiring interfaces, `graph_price` gives a factor of two and `unit_price` spends extra slack to give coefficient one. The overhead exponents have infimum zero. The calculation supplies no linear endpoint.
* Under the ports volume theorem and the history interface, `mc_power` gives a δ independent of the polynomial batch range. For every fixed A ≥ 0 and 0 < λ < δ the strict lower bound u n^(1+λ) holds eventually, simultaneously for every 1 ≤ u ≤ n^A. `single_mc` specializes the batch statement. Multiplicative complexity counts products with affine work free.
* `qp_dichotomy` joins the modified clock theorem and the uniform-destinations lemma for a single mode-tagged family. With their stated realization and time hypotheses, the family has a quasipolynomial clock and charged binary size Ω(t n √log₂ n) at every sufficiently large length throughout each fixed polynomial batch range. The conclusion has **zero dependence on the truth of ports, on arXiv:2610.30054 or on ω ≥ 9/4**. The two implications about the mutually exclusive cases are explicit inputs. The joined program needs no test of the spectral property.
* For the specified full-scan, full-guess implementation, `hostile_ceiling` bounds the clock ratio by (1+4D) G^e in normalized units, where e lies strictly between 0.0020776 and 0.0020777. This concerns an allowed history even if it later has zero weight. The argument supplies no ceiling for a different implementation.
* For fixed positive power caps, `parity_complete` proves the reduction under explicit universal-machine semantics. `volume_upper` limits what an exact trivalent argument can yield for this language. `oracle_obstruction` is a finite adaptive query result. None of these statements separates P and NP.

## Frozen sources and referee corrections

The base commit is `cd5f41df1bd94fb64dd82c49e26573862ebdbe3e`. The [report](../../blueprints/seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md) and [probe](../../blueprints/seam_18a_ports_clockgap_and_matrices/probe_seam18a.py) are read-only inputs. SHA-256 covers every byte.

| Input | SHA-256 |
|---|---|
| SEAM_REPORT.md | `3eabf827308154a69e0efc37e7d3aead28f43f33a2a60dbd32bf33a487f02613` |
| probe_seam18a.py | `a442d144f4928b96700dbe70e3147586c8aac965fb026b21c9361143129cd9b8` |

**P2.** For N = ⌈log₂ n⌉^K the schedule includes **0 < σ < ρ** and **a + 2cz + pGρ < 1/4**. The latter yields o(N^(1/4)) records. The weaker strict inequality with 1/2 suffices for both job length and private guesses under ⌊√N⌋, as proved in `both_caps`. An exponent 3/8 illustrates the difference. The parameter choice in `schedule_exists` satisfies the stronger bound.

**P3.** The value **948 counts arithmetic gates only** for the unspecialized rank-14 tensor square. It includes 196 products and 752 XORs. The full trivalent graph also pays for fan-out-2 copy trees, pins, terminal checks, unused bits and wires. [verify_track97.py](verify_track97.py) constructs separate padded graphs for all 512 binary 3 × 3 matrices and evaluates all 64 assignments of their six named bits. Per graph it checks 61 tables, 69 internal wires and six named legs, giving volume 136. These two counts refer to different constructions and sizes.

## Proof boundaries

| Module suffix | Proved here | Imported mathematically through hypotheses |
|---|---|---|
| Growth, Charge | Exponent algebra, tensor coefficient factorization, flattening, row and splitter counts, ledger, padding, arbitrary blocking | `Rectangular` specializes Theorem 1.2 of arXiv:2610.30054. `Wired` relates the chosen volume function to a concrete local graph bill. |
| Feedback | Triangular existence and uniqueness, exact scalar substitution and the MC contradiction | `HistoryBridge` gives square padding and attachment costs. The November 2026 ports processor result supplies `VolumeGap`. |
| Processor, Padding | Forced extensions, joint parity, chunk count, exponent savings, polynomial padding and volume bounds | Parser, interpreter, path-count and circuit-unrolling semantics are parameters. |
| Derivative, Selector, Batch | Formal derivative, Vandermonde, kernel and parity results, Fourier inversion, profile recovery, partial batch and recurrence | The upstream tagged descent supplies a size window and the recurrence. The Fourier columns satisfy orthogonality and the payload reads separate values. |
| Scale, Dichotomy | Feasible constants, two caps, storage and word bounds, QP absorption and charged case split | The modified November 2026 clock theorem, November 2026 uniform-destinations lemma, joined clock and graph compilation are parameters. |
| Motif, Ceiling, Oracle | Rational log bounds, weighted retention, cumulative losses, minimax and extension-stable transcripts | The specified implementation supplies packing, scan and hidden-bit inequalities. Positive oracle answers have bounded certificates. |

All cost variables are interpreted as upper or lower envelopes in the stated units. The kernel checks the implications. It does not certify a parser, a general RAM compiler, the upstream spectral papers or a particular physical processor. In particular the conditional MC transfer and the charged split are different statements. The latter can use a graph with linear MC on the no-ports branch.

## Audit contract

The final elaborator command of [Audit.lean](Audit.lean) reparses its own source through EOF and checks all local definitions from `main`. It verifies signatures using both ordinary rendering and `pp.explicit`, then runs the zero-trust private import and dependency walk. The executable repeats the private pass. The signature pins include the name, ordinary character length, ordinary text hash, fully explicit text hash and hash of the constructor representation of the kernel type. Lean's hashes are regression checks. The Python verifier independently seals complete source and prose files with SHA-256.

The following block concatenates the component names and types in proof order at width 120, including the final newline. It is compared verbatim. The capstone type itself is checked by walking the conjunction in parallel with its proof and verifying each leaf against its component.

### Verbatim stdout

```text
@RhoFloor.Track97.batch_range : ∀ {A : ℝ},
  0 ≤ A → ∀ᶠ (h : ℝ) in Filter.atTop, ∀ t ≤ (4 * 2 ^ h * (h + 1)) ^ A, t * 2 ^ h ≤ RhoFloor.Track97.processors A h
@RhoFloor.Track97.last_group : ∀ {A η b : ℝ},
  0 ≤ A →
    3 + η < b →
      (∀ᶠ (h : ℝ) in Filter.atTop,
          ∀ (t d j l : ℝ),
            0 ≤ t →
              t ≤ (4 * 2 ^ h * (h + 1)) ^ A →
                1 ≤ d →
                  RhoFloor.Track97.processors A h ≤ j →
                    h ^ b ≤ l → t * 2 ^ h * h ^ (1 + η) / (d * j * l) ≤ h ^ (3 + η - b)) ∧
        Filter.Tendsto (fun h => h ^ (3 + η - b)) Filter.atTop (nhds 0)
@RhoFloor.Track97.descend : ∀ {x : ℕ → ℝ} {h a η A : ℝ},
  1 ≤ h →
    h ^ (-a / 2) ≤ 1 / 2 →
      x 0 ≤ h ^ A →
        (∀ (i : ℕ), x (i + 1) ≤ h ^ (-a / 2) * x i + h ^ (2 * η)) →
          ∀ (L : ℕ), x L ≤ h ^ (A - ↑L * a / 2) + 2 * h ^ (2 * η)
@RhoFloor.Track97.fixed_rounds : ∀ {A a η b δ : ℝ},
  0 < a →
    0 < η →
      0 < δ →
        2 * η < b * δ →
          ∃ L,
            ∀ᶠ (h : ℝ) in Filter.atTop,
              ∀ (x : ℕ → ℝ) (l : ℝ),
                h ^ b ≤ l → x 0 ≤ h ^ A → (∀ (i : ℕ), x (i + 1) ≤ h ^ (-a / 2) * x i + h ^ (2 * η)) → x L < l ^ δ
RhoFloor.Track97.descent_window : ∀ (A : ℝ) {b ξ : ℝ},
  0 < ξ → 1 < b * ξ → ∀ᶠ (u : ℝ) in Filter.atTop, ∀ (j l : ℝ), j ≤ (2 ^ u) ^ (⌈A⌉₊ + 4) → u ^ b ≤ l → j ≤ 2 ^ l ^ ξ
RhoFloor.Track97.hostile_ceiling : ∀ (W P : ℕ → ℝ) {D T G U : ℝ} (L : ℕ),
  0 ≤ D →
    0 < T →
      0 < G →
        (∀ (i : ℕ), 0 ≤ P i) →
          (∀ (i : ℕ), 2048 * P (i + 1) ≤ P i) →
            (∀ (i : ℕ), RhoFloor.Track97.mu * W i - D * P i ≤ W (i + 1)) →
              P 0 ≤ T → W L ≤ T → U ≤ W 0 → U ≤ G * P L → U / T ≤ (1 + 4 * D) * G ^ RhoFloor.Track97.ceilingPower
@RhoFloor.Track97.budget_window : ∀ {a c z d γ : ℝ},
  0 ≤ c → d ≤ min (a - c * z) z → a + 2 * c * z < γ → (1 + 3 * c) * d < γ
@RhoFloor.Track97.flat_capacity : ∀ {G T U jobs : ℝ}, 0 ≤ G → 0 < T → jobs ≤ T → U ≤ G * jobs → U / T ≤ G
@RhoFloor.Track97.tensor_power : ∀ {X Y Z : Type} (r j : ℕ) (a : X → Fin r → ZMod 2) (b : Y → Fin r → ZMod 2)
  (c : Z → Fin r → ZMod 2) (M : X → Y → Z → ZMod 2),
  (∀ (x : X) (y : Y) (z : Z), ∑ i, a x i * b y i * c z i = M x y z) →
    ∀ (x : Fin j → X) (y : Fin j → Y) (z : Fin j → Z),
      ∑ p, ((∏ i, a (x i) (p i)) * ∏ i, b (y i) (p i)) * ∏ i, c (z i) (p i) = ∏ i, M (x i) (y i) (z i)
@RhoFloor.Track97.axis_size : ∀ {r src dst j i : ℕ}, i ≤ j → src ≤ r → dst ≤ r → dst ^ i * src ^ (j - i) ≤ r ^ j
@RhoFloor.Track97.xor_rows : ∀ {r : ℕ} (d : Fin r → ℕ),
  1 ≤ r → (∀ (i : Fin r), d i ≤ r) → ∑ i, (d i - 1 + if d i = 0 then 1 else 0) ≤ r * r
@RhoFloor.Track97.tree_account : ∀ {u v : ℕ}, 0 < u → 0 < v → u - 1 + (v - 1) + 1 = u + v - 1
@RhoFloor.Track97.copy_count : ∀ {s g : ℕ} (uses : Fin s → ℕ),
  ∑ i, uses i ≤ 2 * g → ∑ i, (uses i - 1) ≤ 2 * g ∧ (∑ i, if uses i = 0 then 1 else 0) ≤ s
RhoFloor.Track97.charged : ∀ (r j : ℕ), RhoFloor.Track97.ledger r j ≤ (48 * ↑r ^ 2 + 62) * (↑j + 1) * ↑r ^ j
@RhoFloor.Track97.pad_level : ∀ {m : ℕ},
  1 < ↑m →
    ∀ {q : ℝ},
      1 ≤ q →
        q ≤ ↑m ^ RhoFloor.Track97.level m q ∧
          ↑m ^ RhoFloor.Track97.level m q ≤ ↑m * q ∧ ↑(RhoFloor.Track97.level m q) ≤ Real.log q / Real.log ↑m + 1
@RhoFloor.Track97.pay_level : ∀ {m r : ℕ} {θ τ : ℝ},
  1 < ↑m →
    0 < τ →
      0 ≤ θ →
        ↑r ≤ ↑m ^ (θ + τ / 2) →
          ∀ᶠ (q : ℝ) in Filter.atTop, RhoFloor.Track97.ledger r (RhoFloor.Track97.level m q) ≤ q ^ (θ + τ)
@RhoFloor.Track97.rank_floor : ∀ {k m r : ℕ}, 1 ≤ m → RhoFloor.Track97.Rank k m r → m ^ (k + 1) ≤ r
@RhoFloor.Track97.bill_bound : ∀ {r j g s : ℕ},
  1 ≤ r →
    ∀ (rows : Fin (3 * j * r ^ j) → Fin r → ℕ) (load : Fin s → ℕ),
      (∀ (i : Fin (3 * j * r ^ j)) (a : Fin r), rows i a ≤ r) →
        g ≤ RhoFloor.Track97.fiberBill rows + 2 * r ^ j →
          s ≤ g + 3 * r ^ j →
            ∑ i, load i ≤ 2 * g → ↑(RhoFloor.Track97.graphBill g (r ^ j) load) ≤ RhoFloor.Track97.ledger r j
@RhoFloor.Track97.graph_price : ∀ {v : RhoFloor.Track97.Price},
  RhoFloor.Track97.Rectangular →
    RhoFloor.Track97.Wired v →
      ∀ {ε : ℝ},
        0 < ε →
          ∃ k,
            0 < k ∧
              ∀ᶠ (q : ℕ) in Filter.atTop,
                ∀ (B : Fin q → Fin q → ZMod 2) (T : ℕ), q ^ k ≤ T → v q B T ≤ 2 * ↑T * ↑q ^ (1 + ε)
@RhoFloor.Track97.unit_price : ∀ {v : RhoFloor.Track97.Price},
  RhoFloor.Track97.Rectangular →
    RhoFloor.Track97.Wired v →
      ∀ {ε ξ : ℝ},
        0 < ε →
          0 < ξ →
            ∃ k,
              0 < k ∧
                ∀ᶠ (q : ℕ) in Filter.atTop,
                  ↑(q ^ k) ≤ 2 ^ ↑q ^ ξ ∧
                    ∀ (B : Fin q → Fin q → ZMod 2) (T : ℕ), q ^ k ≤ T → v q B T ≤ ↑T * ↑q ^ (1 + ε)
@RhoFloor.Track97.odd_coeff : ∀ {K : Type} [inst : Field K] [CharP K 2] (p : Polynomial K),
  Polynomial.derivative p = 0 ↔ ∀ (i : ℕ), ¬2 ∣ i → p.coeff i = 0
@RhoFloor.Track97.derivative_counts : ∀ {K : Type} [inst : Field K] [CharP K 2] [inst_2 : Fintype K] (m : K → ℕ),
  Polynomial.derivative (∏ x, RhoFloor.Track97.upward x ^ m x) = 0 ↔ ∀ (x : K), x ≠ 0 → 2 ∣ m x
@RhoFloor.Track97.even_power_sums : ∀ {K : Type} [inst : Field K] [CharP K 2] {s : ℕ} (x : Fin s → K) (k : ℕ),
  ∑ i, x i ^ (k * 2) = (∑ i, x i ^ k) ^ 2
@RhoFloor.Track97.fill_moments : ∀ {K : Type} [inst : Field K] [CharP K 2] {s : ℕ} (x : Fin s → K),
  2 ∣ s → (∀ i < s, ¬2 ∣ i → ∑ j, x j ^ i = 0) → ∀ i < s, ∑ j, x j ^ i = 0
@RhoFloor.Track97.vandermonde_moments : ∀ {K : Type} [inst : Field K] [CharP K 2] {d : ℕ} (x : Fin d → K),
  Function.Injective x →
    ∀ (count : Fin d → ℕ), (∀ (j : Fin d), ∑ i, x i ^ ↑j * ↑(count i) = 0) → ∀ (i : Fin d), 2 ∣ count i
@RhoFloor.Track97.schedule_exists : ∀ {c pW pE pD pG pT : ℝ},
  1 ≤ c →
    0 ≤ pW →
      0 ≤ pE → 0 ≤ pD → 0 ≤ pG → 0 ≤ pT → ∃ K a z b ρ σ δ, RhoFloor.Track97.Schedule K a c z b ρ σ δ pW pE pD pG pT
@RhoFloor.Track97.mode_overhead : ∀ {S : RhoFloor.Track97.Cost} {C c : ℝ},
  0 < c →
    0 < C →
      (∀ (A : ℝ),
          0 ≤ A →
            ∀ᶠ (n : ℕ) in Filter.atTop,
              ∀ (t : ℕ), 1 ≤ t → ↑t ≤ ↑n ^ A → c * ↑t * ↑n * √(Real.logb 2 ↑n) ≤ C * (S n t + ↑t * ↑n)) →
        RhoFloor.Track97.ChargedOmega S
@RhoFloor.Track97.pad_fourier : ∀ {n N : ℝ}, 1296 ≤ n → n ≤ 36 * N → n * √(Real.logb 2 n) ≤ 72 * (N * √(Real.logb 2 N))
@RhoFloor.Track97.phase_shift : ∀ {X Y : Type} [inst : Fintype Y] [inst_1 : DecidableEq X] [inst_2 : DecidableEq Y]
  (L : X → Y) (shift : X → X) (phase : Y → Y),
  Function.Injective L →
    (∀ (x : X), L (shift x) = phase (L x)) →
      ∀ (x z : X), (∑ y, ∑ w, if y = L x ∧ w = phase y ∧ w = L z then 1 else 0) = if z = shift x then 1 else 0
@RhoFloor.Track97.charged_split : ∀ {ports : Prop} {K : ℕ} {a c z b ρ σ δ pW pE pD pG pT : ℝ},
  RhoFloor.Track97.Schedule K a c z b ρ σ δ pW pE pD pG pT →
    ∀ {V D S : RhoFloor.Track97.Cost} {N : ℕ → ℝ} {C : ℝ},
      0 < C →
        (RhoFloor.Track97.Schedule K a c z b ρ σ δ pW pE pD pG pT → ports → RhoFloor.Track97.ModifiedClock V K σ δ) →
          (¬ports → RhoFloor.Track97.Destinations D N) →
            (∀ᶠ (n : ℕ) in Filter.atTop,
                ↑n ≤ 36 * N n ∧ ∀ (t : ℕ), 1 ≤ t → max (V n t) (D n t) ≤ C * (S n t + ↑t * ↑n)) →
              RhoFloor.Track97.ChargedOmega S
@RhoFloor.Track97.qp_dichotomy : ∀ {ports : Prop} {K : ℕ} {a c z b ρ σ δ pW pE pD pG pT : ℝ},
  RhoFloor.Track97.Schedule K a c z b ρ σ δ pW pE pD pG pT →
    ∀ (F : (n : ℕ) → (Fin n → Bool) → Bool) (size : (n t : ℕ) → ((Fin t → Fin n → Bool) → Bool) → ℝ) (time : ℕ → ℝ)
      {p : ℝ},
      0 ≤ p →
        (∀ᶠ (n : ℕ) in Filter.atTop, time n ≤ ↑n ^ p * 2 ^ √(RhoFloor.Track97.scale K n)) →
          ∀ {V D : RhoFloor.Track97.Cost} {N : ℕ → ℝ} {C : ℝ},
            0 < C →
              (RhoFloor.Track97.Schedule K a c z b ρ σ δ pW pE pD pG pT →
                  ports → RhoFloor.Track97.ModifiedClock V K σ δ) →
                (¬ports → RhoFloor.Track97.Destinations D N) →
                  (∀ᶠ (n : ℕ) in Filter.atTop,
                      ↑n ≤ 36 * N n ∧
                        ∀ (t : ℕ),
                          1 ≤ t →
                            max (V n t) (D n t) ≤ C * (size n t (RhoFloor.Track97.batchFunction F n t) + ↑t * ↑n)) →
                    (∀ᶠ (n : ℕ) in Filter.atTop, time n ≤ 2 ^ RhoFloor.Track97.bits n ^ (K + 1)) ∧
                      RhoFloor.Track97.ChargedOmega fun n t => size n t (RhoFloor.Track97.batchFunction F n t)
@RhoFloor.Track97.triangular : ∀ {s : ℕ} (L R : RhoFloor.Track97.Operand s), ∃! p, RhoFloor.Track97.Consistent L R p
@RhoFloor.Track97.close_history : ∀ {s : ℕ} (L R : RhoFloor.Track97.Operand s) (out : (Fin s → ZMod 2) → ZMod 2)
  [inst : DecidablePred (RhoFloor.Track97.Consistent L R)] {p : Fin s → ZMod 2},
  RhoFloor.Track97.Consistent L R p → (∑ q, if RhoFloor.Track97.Consistent L R q then out q else 0) = out p
@RhoFloor.Track97.substitution : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (network : X → Y → ZMod 2)
  (graph context : X → ZMod 2),
  (∀ (x : X), ∑ y, network x y = graph x) → ∑ x, ∑ y, context x * network x y = ∑ x, context x * graph x
RhoFloor.Track97.self_loop : (∑ p, if p = p * 1 then 1 else 0) = 0
@RhoFloor.Track97.mc_power : ∀ {v : RhoFloor.Track97.Price} {mc vol : RhoFloor.Track97.Cost} {ports : Prop},
  ports →
    RhoFloor.Track97.Rectangular →
      RhoFloor.Track97.Wired v →
        (ports → ∃ δ σ, 0 < δ ∧ 0 < σ ∧ RhoFloor.Track97.VolumeGap vol δ σ) →
          ∀ {C : ℝ},
            0 ≤ C →
              RhoFloor.Track97.HistoryBridge mc vol v C →
                ∃ δ,
                  0 < δ ∧
                    ∀ (A l : ℝ),
                      0 ≤ A →
                        0 < l →
                          l < δ →
                            ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (u : ℕ), 1 ≤ u → ↑u ≤ ↑n ^ A → ↑u * ↑n ^ (1 + l) < mc n u
@RhoFloor.Track97.single_mc : ∀ {mc : RhoFloor.Track97.Cost} {l : ℝ},
  (∀ᶠ (n : ℕ) in Filter.atTop, ∀ (u : ℕ), 1 ≤ u → ↑u ≤ ↑n ^ 0 → ↑u * ↑n ^ (1 + l) < mc n u) →
    ∀ᶠ (n : ℕ) in Filter.atTop, ↑n ^ (1 + l) < mc n 1
@RhoFloor.Track97.power_ratio : ∀ {a b : ℝ}, a < b → Filter.Tendsto (fun x => x ^ a / x ^ b) Filter.atTop (nhds 0)
@RhoFloor.Track97.absorb : ∀ {a b : ℝ} (C : ℝ), a < b → ∀ᶠ (x : ℝ) in Filter.atTop, C * x ^ a < x ^ b
@RhoFloor.Track97.absorb_log : ∀ {a : ℝ} (C : ℝ), 0 < a → ∀ᶠ (x : ℝ) in Filter.atTop, C * Real.log x < x ^ a
@RhoFloor.Track97.poly_batch : ∀ {σ : ℝ} (A C : ℝ), 0 < σ → 0 < C → ∀ᶠ (n : ℝ) in Filter.atTop, C * n ^ A ≤ 2 ^ n ^ σ
RhoFloor.Track97.exponent : ∀ (k : ℝ), 0 < k → k * 1 < 1 * (k + 1) ∧ (2 * k + 1) ^ 2 / (4 * k) = k + 1 + 1 / (4 * k)
@RhoFloor.Track97.choose_block : ∀ {ε : ℝ}, 0 < ε → ∃ k, 0 < k ∧ ∃ τ, 0 < τ ∧ 1 / (4 * ↑k) + τ < ε
RhoFloor.Track97.loss_inf : ⨅ k, 1 / (4 * (↑k + 1)) = 0
RhoFloor.Track97.blocking : ∀ (k : ℕ) {q T ε τ : ℝ},
  1 ≤ q → q ^ k ≤ T → 1 / (4 * ↑k) + τ ≤ ε → ↑⌈T / q ^ k⌉₊ * q ^ (↑k + 1 + 1 / (4 * ↑k) + τ) ≤ 2 * T * q ^ (1 + ε)
RhoFloor.Track97.retention_factor : RhoFloor.Track97.mu ^ 2 = 31 / 32 ∧
  1 / 2 ≤ RhoFloor.Track97.mu ∧ RhoFloor.Track97.mu ≤ 1
RhoFloor.Track97.beta_factor : 2 ^ RhoFloor.Track97.beta = RhoFloor.Track97.mu⁻¹
RhoFloor.Track97.certified_beta : 2290184e-8 < RhoFloor.Track97.beta ∧ RhoFloor.Track97.beta < 2290185e-8
RhoFloor.Track97.certified_ceiling : 20776e-7 < RhoFloor.Track97.ceilingPower ∧
  RhoFloor.Track97.ceilingPower < 20777e-7 ∧
    10388e-7 < RhoFloor.Track97.ceilingPower / 2 ∧ RhoFloor.Track97.ceilingPower / 2 < 103885e-8
RhoFloor.Track97.demand_cs : ∀ (x y : ℝ), (x + y) ^ 2 ≤ 4 / 3 * (3 * x ^ 2 + y ^ 2)
@RhoFloor.Track97.balanced : ∀ {x y : ℝ},
  0 ≤ x →
    0 ≤ y →
      ∀ (w : Fin 4 → ℝ),
        (∀ (i : Fin 4), 0 < w i) →
          ∑ i, w i = 4 / 3 →
            RhoFloor.Track97.mu * (x + y) - 4 ≤ ∑ i, RhoFloor.Track97.payload x y (w i) ∧
              ∑ i, RhoFloor.Track97.payload x y (w i) ^ 2 / w i ≤ 31 / 32 * (3 * x ^ 2 + y ^ 2)
@RhoFloor.Track97.both_layouts : ∀ {x y : ℝ},
  0 ≤ x →
    0 ≤ y →
      ∀ (u v : Fin 4 → ℝ),
        (∀ (i : Fin 4), 0 < u i) →
          (∀ (i : Fin 4), 0 < v i) →
            ∑ i, u i = 4 / 3 →
              ∑ i, v i = 4 / 3 →
                RhoFloor.Track97.mu * (x + y) - 4 ≤
                    min (∑ i, RhoFloor.Track97.payload x y (u i)) (∑ i, RhoFloor.Track97.payload x y (v i)) ∧
                  ∑ i, RhoFloor.Track97.payload x y (u i) ^ 2 / u i +
                      ∑ i, RhoFloor.Track97.payload x y (v i) ^ 2 / v i ≤
                    31 / 16 * (3 * x ^ 2 + y ^ 2)
@RhoFloor.Track97.packing_factor : ∀ {d : ℕ}, 4 ≤ d → 2 ^ 11 ≤ 2 ^ (2 * d + 1) * d
RhoFloor.Track97.geometric_loss : ∀ (W P : ℕ → ℝ) (D : ℝ),
  0 ≤ D →
    (∀ (i : ℕ), 0 ≤ P i) →
      (∀ (i : ℕ), 2048 * P (i + 1) ≤ P i) →
        (∀ (i : ℕ), RhoFloor.Track97.mu * W i - D * P i ≤ W (i + 1)) →
          ∀ (L : ℕ), RhoFloor.Track97.mu ^ L * (W 0 - 4 * D * P 0) ≤ W L - 4 * D * P L ∧ 2048 ^ L * P L ≤ P 0
@RhoFloor.Track97.minimax : ∀ {G L : ℝ},
  0 < G → min (2 ^ (RhoFloor.Track97.beta * L)) (G / 2 ^ (11 * L)) ≤ G ^ RhoFloor.Track97.ceilingPower
@RhoFloor.Track97.sqrt_ceiling : ∀ {n : ℝ},
  0 ≤ n → √n ^ RhoFloor.Track97.ceilingPower = n ^ (RhoFloor.Track97.ceilingPower / 2)
@RhoFloor.Track97.direct_bit : ∀ {I : Type} (i : I), RhoFloor.Track97.Certificate (fun x => decide (x i = 1)) 1
@RhoFloor.Track97.stable_step : ∀ {I : Type} {k : ℕ} {q : (I → ZMod 2) → Bool},
  RhoFloor.Track97.Certificate q k →
    ∀ (S : Finset I) (x : I → ZMod 2),
      ∃ T y,
        S ⊆ T ∧
          T.card ≤ S.card + k ∧
            RhoFloor.Track97.Agree S x y ∧ ∀ (z : I → ZMod 2), RhoFloor.Track97.Agree T y z → q z = q y
@RhoFloor.Track97.stable_transcript : ∀ {I : Type} {query : List Bool → (I → ZMod 2) → Bool} {k : ℕ},
  (∀ (h : List Bool), RhoFloor.Track97.Certificate (query h) k) →
    ∀ (n : ℕ),
      ∃ S x,
        S.card ≤ n * k ∧
          ∀ (y : I → ZMod 2),
            RhoFloor.Track97.Agree S x y → RhoFloor.Track97.transcript query y n = RhoFloor.Track97.transcript query x n
@RhoFloor.Track97.oracle_obstruction : ∀ {I : Type} [inst : Fintype I] {query : List Bool → (I → ZMod 2) → Bool}
  {k n : ℕ},
  (∀ (h : List Bool), RhoFloor.Track97.Certificate (query h) k) →
    n * k < Fintype.card I →
      ∃ x y, RhoFloor.Track97.transcript query x n = RhoFloor.Track97.transcript query y n ∧ ∑ i, x i ≠ ∑ i, y i
@RhoFloor.Track97.processor_member : ∀ {paths : ℕ → (m : ℕ) → RhoFloor.Track97.Word m → ℕ} {work : ℕ → ℕ → ℕ}
  {V : RhoFloor.Track97.Language} (code : ℕ) (jobs : ℕ → ℕ),
  (∀ (m : ℕ), work code m ≤ (m + 2) ^ 100) →
    ∀ (test : (m : ℕ) → RhoFloor.Track97.Word m → Fin (jobs m) → RhoFloor.Track97.Word m → ZMod 2),
      (∀ (m : ℕ) (x : RhoFloor.Track97.Word m), V m x = ∏ i, ∑ p, test m x i p) →
        (∀ (m : ℕ) (x : RhoFloor.Track97.Word m), ↑(paths code m x) = ∑ f, ∏ i, test m x i (f i)) →
          RhoFloor.Track97.ParityClass paths work V
@RhoFloor.Track97.power_padding : ∀ {γ : ℝ},
  0 < γ →
    ∀ (p : ℕ),
      ∃ K,
        p ≤ K ∧
          ∀ (m : ℕ), (m + 2) ^ p ≤ ⌊↑((m + 2) ^ K) ^ γ⌋₊ ∧ (m + 2) ^ p ≤ ((m + 2) ^ K) ^ 20 ∧ (m + 2) ^ p ≤ (m + 2) ^ K
@RhoFloor.Track97.parity_complete : ∀ {γ : ℝ},
  0 < γ →
    ∀ (paths : ℕ → (m : ℕ) → RhoFloor.Track97.Word m → ℕ) (work : ℕ → ℕ → ℕ) (V : RhoFloor.Track97.Language),
      RhoFloor.Track97.ParityClass paths work V →
        ∀ (print : RhoFloor.Track97.Printer) (ticks : ℕ → ℕ → ℕ → ℕ),
          (∀ (code K : ℕ), ∃ d, ∀ (m : ℕ), ticks code ((m + 2) ^ K) m ≤ (m + 2) ^ d) →
            (∀ (code n m : ℕ),
                work code m ≤ n →
                  work code m ≤ ⌊↑n ^ γ⌋₊ →
                    work code m ≤ n ^ 20 →
                      ∀ (x : RhoFloor.Track97.Word m), V n (print code n m x) = ↑(paths code m x)) →
              RhoFloor.Track97.ParityClass paths work V ∧
                ∀ (L : RhoFloor.Track97.Language),
                  RhoFloor.Track97.ParityClass paths work L → RhoFloor.Track97.Reduces print ticks L V
RhoFloor.Track97.volume_upper : ∀ (vol : ℕ → ℕ → ℕ) (gates pins : ℕ → ℕ) (d : ℕ),
  (∀ (n : ℕ), gates n + pins n ≤ n ^ d) →
    (∀ (n t : ℕ), vol n t ≤ t * (4 * (gates n + 2 * gates n + pins n))) →
      ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (t : ℕ), vol n t ≤ t * n ^ (d + 1)
@RhoFloor.Track97.forced_suffix : ∀ {P : Type} [inst : Fintype P] (left weight : P → ℕ),
  (∑ p, ∑ z, if z = fun x => false then weight p else 0) = ∑ p, weight p
@RhoFloor.Track97.chunk_fill : ∀ {J H L G m p c : ℕ} (used : Fin c → ℕ),
  H = 1 + L + G →
    2 * (1 + L + G) < J →
      (∀ (i : Fin c), J < used i + H) → ∑ i, used i ≤ (1 + L) * m + p → (c + 1) * J ≤ J + 2 * ((1 + L) * m + p)
RhoFloor.Track97.pin_filler : ∀ (a : ZMod 2) (k : ℕ), (∑ z, if z = fun x => false then a else 0) = a ∧ ∑ _b, a = 0
@RhoFloor.Track97.contraction : ∀ {H I P : Type} [inst : Fintype H] [inst_1 : Fintype I] [inst_2 : DecidableEq I]
  [inst_3 : Fintype P] (test : H → I → P → ZMod 2), ∑ h, ∑ f, ∏ i, test h i (f i) = ∑ h, ∏ i, ∑ p, test h i p
@RhoFloor.Track97.weight_claims : ∀ {I P : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype P]
  (α : ZMod 2) (e N : I → P → ℕ), ∑ f, (α ^ ∑ i, e i (f i)) * ∏ i, ↑(N i (f i)) = ∏ i, ∑ p, α ^ e i p * ↑(N i p)
RhoFloor.Track97.diagonal : ∀ (z count : ZMod 2), z = 1 + count → count = z → False
@RhoFloor.Track97.private_growth : ∀ {a c z ρ pG pT : ℝ},
  c * z < a / 4 →
    3 * a / 2 + pG * ρ < 1 / 4 →
      13 * a / 4 + pT * ρ < 2 →
        a + 2 * c * z < 3 * a / 2 ∧
          c * z + 2 * (a + 2 * c * z) < 13 * a / 4 ∧
            Filter.Tendsto (fun n => n ^ (a + 2 * c * z + pG * ρ) / n ^ (1 / 4)) Filter.atTop (nhds 0) ∧
              Filter.Tendsto (fun n => n ^ (2 * a + 5 * c * z + pT * ρ) / n ^ 2) Filter.atTop (nhds 0)
@RhoFloor.Track97.public_saving : ∀ {a c z b p ρ : ℝ},
  2 * b + p * ρ < min (a - c * z) (min z (1 + b)) →
    Filter.Tendsto (fun n => (n ^ (-a + c * z) + n ^ (-z) + n ^ (-(1 + b))) * n ^ (p * ρ) / n ^ (-2 * b)) Filter.atTop
      (nhds 0)
RhoFloor.Track97.enumeration_time : ∀ (p : ℝ), ∀ᶠ (n : ℝ) in Filter.atTop, n ^ p * 2 ^ √n ≤ 2 ^ (2 * √n)
@RhoFloor.Track97.joint_verifier : ∀ {jobs n : ℕ},
  jobs ≤ n → ∀ (steps : Fin jobs → ℕ), (∀ (i : Fin jobs), steps i ≤ n ^ 20) → ∑ i, steps i + n ^ 100 ≤ n ^ 21 + n ^ 100
@RhoFloor.Track97.parity_paths : ∀ {I P : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype P]
  (accept : I → P → ZMod 2), ∑ tape, ∏ i, accept i (tape i) = ∏ i, ∑ path, accept i path
RhoFloor.Track97.bits_top : Filter.Tendsto RhoFloor.Track97.bits Filter.atTop Filter.atTop
@RhoFloor.Track97.scale_top : ∀ {K : ℕ}, 1 ≤ K → Filter.Tendsto (RhoFloor.Track97.scale K) Filter.atTop Filter.atTop
@RhoFloor.Track97.choose_scale : ∀ {σ ρ δ : ℝ},
  0 < σ → σ < ρ → 0 < δ → ∃ K, 1 ≤ K ∧ 1 < ↑K * σ ∧ 1 < ↑K * ρ ∧ 1 / 2 < ↑K * δ
@RhoFloor.Track97.both_caps : ∀ {a c z pG ρ : ℝ},
  a + 2 * c * z + pG * ρ < 1 / 2 →
    ∀ (C : ℝ),
      ∀ᶠ (N : ℝ) in Filter.atTop,
        ∀ (len guesses : ℕ), max ↑len ↑guesses ≤ C * N ^ (a + 2 * c * z + pG * ρ) → len ≤ ⌊√N⌋₊ ∧ guesses ≤ ⌊√N⌋₊
@RhoFloor.Track97.record_slack : ∀ {a c z pG ρ σ : ℝ},
  0 < σ →
    σ < ρ →
      a + 2 * c * z + pG * ρ < 1 / 4 →
        0 < ρ ∧
          a + 2 * c * z + pG * ρ < 1 / 2 ∧
            Filter.Tendsto (fun N => N ^ (a + 2 * c * z + pG * ρ) / N ^ (1 / 4)) Filter.atTop (nhds 0)
@RhoFloor.Track97.eval_ratio : ∀ {δ b p ρ C : ℝ},
  0 ≤ p →
    0 < C →
      δ + p * ρ < b →
        ∀ (w : ℝ → ℝ),
          (∀ᶠ (N : ℝ) in Filter.atTop, 0 ≤ w N ∧ w N ≤ C * N ^ ρ) →
            Filter.Tendsto (fun N => N ^ (δ - b) * w N ^ p) Filter.atTop (nhds 0)
@RhoFloor.Track97.absorb_batches : ∀ {K : ℕ} {σ : ℝ},
  1 < ↑K * σ → ∀ (A : ℝ), 0 ≤ A → ∀ᶠ (n : ℕ) in Filter.atTop, ↑n ^ A ≤ 2 ^ RhoFloor.Track97.scale K n ^ σ
@RhoFloor.Track97.qp_clock : ∀ {K : ℕ},
  1 ≤ K →
    ∀ {p : ℝ},
      0 ≤ p →
        ∀ᶠ (n : ℕ) in Filter.atTop, ↑n ^ p * 2 ^ √(RhoFloor.Track97.scale K n) ≤ 2 ^ RhoFloor.Track97.bits n ^ (K + 1)
@RhoFloor.Track97.storage : ∀ {K : ℕ} {ρ δ : ℝ},
  1 < ↑K * ρ →
    0 ≤ δ →
      ∀ (t : ℕ → ℝ),
        (∀ (n : ℕ), 0 < t n) →
          Filter.Tendsto (fun n => t n * ↑n * RhoFloor.Track97.scale K n ^ δ / RhoFloor.Track97.replicas K n ρ (t n))
            Filter.atTop (nhds 0)
@RhoFloor.Track97.word_budget : ∀ {K : ℕ} {ρ σ : ℝ},
  1 ≤ K →
    1 < ↑K * ρ →
      0 < σ →
        σ < ρ →
          ∀ᶠ (n : ℕ) in Filter.atTop,
            ∀ (t : ℝ),
              1 ≤ t →
                t ≤ 2 ^ RhoFloor.Track97.scale K n ^ σ →
                  have Y := RhoFloor.Track97.scale K n ^ ρ;
                  have R := RhoFloor.Track97.replicas K n ρ t;
                  Y ≤ Real.logb 2 R ∧
                    Real.logb 2 R ≤ 3 * Y ∧
                      20 * Y ≤ RhoFloor.Track97.wordBits n R ∧ RhoFloor.Track97.wordBits n R ≤ 81 * Y
@RhoFloor.Track97.bucket_onto : ∀ {s d : ℕ} {tag : Fin s → Fin d},
  Function.Surjective tag → Function.Surjective ⇑(RhoFloor.Track97.bucket tag)
@RhoFloor.Track97.kernel_size : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] {s d : ℕ}
  (f : (Fin s → K) →ₗ[K] Fin d → K),
  Function.Surjective ⇑f → Module.finrank K ↥f.ker = s - d ∧ Fintype.card ↥f.ker = Fintype.card K ^ (s - d)
@RhoFloor.Track97.selector_size : ∀ {s d : ℕ} {tag : Fin s → Fin d},
  Function.Surjective tag →
    Module.finrank (ZMod 2) ↥(RhoFloor.Track97.bucket tag).ker = s - d ∧
      Fintype.card ↥(RhoFloor.Track97.bucket tag).ker = 2 ^ (s - d) ∧
        ↑(Fintype.card ↥(RhoFloor.Track97.bucket tag).ker) = if d = s then 1 else 0
@RhoFloor.Track97.parity_pin : ∀ {K : Type} [inst : Zero K] {s d : ℕ} (tag : Fin s → Fin d) (x : Fin d → K),
  Function.Injective x →
    ∀ (z : Fin s → ZMod 2),
      (∑ i, z i = 0 ∧ ∀ (j : Fin d), x j ≠ 0 → (RhoFloor.Track97.bucket tag) z j = 0) ↔
        z ∈ (RhoFloor.Track97.bucket tag).ker
@RhoFloor.Track97.zero_repair : ∀ {K : Type} [inst : Fintype K] [inst_1 : Zero K] [inst_2 : DecidableEq K]
  (m : K → ZMod 2) (s : ℕ),
  ∑ x, m x = ↑s → ((∀ (x : K), x ≠ 0 → m x = 0) ↔ ∀ (x : K), (m x + if x = 0 then ↑s else 0) = 0)
@RhoFloor.Track97.masked_row : ∀ {K : Type} [inst : Zero K] [inst_1 : DecidableEq K] {s : ℕ} (x : Fin s → K)
  (z : Fin s → ZMod 2) {a : K}, a ≠ 0 → (∑ i, if (if z i = 1 then x i else 0) = a then 1 else 0) = ∑ i with x i = a, z i
@RhoFloor.Track97.fourier_invert : ∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] [inst_2 : DecidableEq I]
  (L D : I → I → K),
  (∀ (i j : I), ∑ u, D i u * L u j = if i = j then 1 else 0) →
    ∀ (x : I → K) (i : I), ∑ u, D i u * ∑ j, L u j * x j = x i
@RhoFloor.Track97.profile : ∀ {I J K P : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Field K]
  (addr : I → I) (pay want : I → P) (phase : P → J → K),
  Function.Injective phase →
    (∀ (i : I), phase (want i) ≠ 0) →
      (∀ (i : I) (j : J), ∑ u with addr u = i, phase (pay u) j = phase (want i) j) →
        Function.Bijective addr ∧ ∀ (u : I), pay u = want (addr u)
@RhoFloor.Track97.selector_sum : ∀ {K : Type} [inst : Zero K] [inst_1 : DecidableEq K] {s d : ℕ} (tag : Fin s → Fin d),
  Function.Surjective tag →
    ∀ (x : Fin d → K),
      Function.Injective x →
        (∑ z, if ∑ i, z i = 0 ∧ ∀ (j : Fin d), x j ≠ 0 → (RhoFloor.Track97.bucket tag) z j = 0 then 1 else 0) =
          if d = s then 1 else 0
@RhoFloor.Track97.eval_onto : ∀ {K : Type} [inst : Field K] {s d : ℕ},
  d ≤ s → ∀ (x : Fin d → K), Function.Injective x → ∀ (y : Fin d → K), ∃ a, ∀ (i : Fin d), ∑ j, x i ^ ↑j * a j = y i
@RhoFloor.Track97.eval_parity : ∀ {K : Type} [inst : Field K] [CharP K 2] [inst_2 : Fintype K] {s d : ℕ},
  d ≤ s →
    ∀ (x : Fin d → K),
      Function.Injective x →
        Fintype.card ↥(RhoFloor.Track97.evaluate s x).ker = Fintype.card K ^ (s - d) ∧
          ↑(Fintype.card ↥(RhoFloor.Track97.evaluate s x).ker) = if d = s then 1 else 0
```
