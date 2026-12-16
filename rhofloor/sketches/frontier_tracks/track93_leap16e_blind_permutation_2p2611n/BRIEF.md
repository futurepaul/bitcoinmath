# Track 93 · Leap 16E · The blind permutation

This package studies even permutations of the binary cube in the clean Toffoli model of Track 67. Every logical input, output and return edge uses the original width. Affine masks are free. The detector may use an arbitrary number of moment rows.

**Formal boundary.** The Lean theorems `baseline_construction` and `upgrade_construction` reduce the two eventual prices to finite combinatorial and numerical hypotheses on one block. They prove the existence of the polynomial list, survival of enough centers and samples, global assembly, separation and the clean price from those hypotheses. The supplied finite parameters and the counting argument for those hypotheses are in the proof draft and rational replay. A Lean construction of the particular finite sets with the required counts remains open. The Lean selector `family` is noncomputable. The deterministic forward and inverse algorithms and their polynomial time bounds are on paper.

| Family | Eventual integer lower bound | Rational consequence | Local argument |
|---|---|---|---|
| Frozen report | `2N + ⌊.602N⌋ − ⌊.3409N⌋ − 2` | `2.2611N − 3` | Binary rank and one linear functional |
| Referee §5 | `2N + ⌊.6332N⌋ − ⌊.36677N⌋ − 2` | `2.26643N − 3` | Prune at each anchor, then optimize weighted collisions |

The upgrade changes the local selection rule. It is a separate family. Both sets of strict entropy inequalities, both floor implications for every natural width, and the universal weighted collision theorem are proved in Lean. The collision theorem assumes the stated rank inequalities on every subset of the support. It allows arbitrary real probability masses, including zero.

**Unconditional finite result.** At width eight the same 92 moved words support two even permutations with positive-column rank 90. The 78+14 split preserves a nonconstant two-AND signal missed by every test of degree at most three. The 71+21 split detects every nonconstant signal of that budget. Lean proves both claims, including the universal quantifiers over the test and signal spaces.

## Provenance and interface

The unchanged Stage 1 base is `d5711965fe12a38dd5c8d0518f6e64661142e180`. The verifier checks the following files in `sketches/blueprints/leap_16e_blind_permutation/` by raw bytes.

| File | SHA-256 |
|---|---|
| `LEAP_REPORT.md` | `6aabcdedb42880219178f4c1e865bddaf3bc6147914d156e5c29559780115ff4` |
| `probe_leap16e.py` | `d76db2a843be4c166b9587f208f661aeaeb52394e2ad378d8d7d057631a32fa3` |

The referee found three points to clarify.

1. Report §8 uses **20 = 4 × (1 + 4)** samples per center. The printed 24 is a typo. The total is `27 × C(20,2) = 5,130`.
2. The probe comment should say **four** residual bits. Five positions are already occupied by three original ones and two target zeros. The code enumerates the correct four positions.
3. The rows can have degree **at most** `r`. `detector_separates` proves `Track67.Separated` directly. `detector_price` invokes `two_end` from `Track67Flags`. The exact-degree `Layout.Detects` interface would require a different premise.

## Where to look

All module suffixes below follow `RhoFloor.Frontier.Track93`. The umbrella theorem is `RhoFloor.Track93.track93_master_capstone`. Its conjuncts are the public component statements in file order. Its proof leaves are direct references to those theorems.

| Concern | Modules |
|---|---|
| Program powers, constant flats, clean composition | Geometry |
| Directed swaps, parity, propagation, arbitrary interpolation | Cycles, Matching, Rows |
| Dense incidence, ANF inversion, calibrated row realization and green dimension | Calibration, Readings |
| Finite Ramsey extraction and pair geometry | Ramsey, Pairs, Means |
| Limited independence, centered moments and exact finite selection | Isolation, Uniform, Tail, Events, Risk, Failure, Selection |
| Rank accounting and arbitrary weighted draws | Collision, Greedy, Rank, Energy, Draws, Simplex, Retained, Savings |
| Rational log tests, entropy and price floors | Log, Entropy, Rates |
| Local table to global matching, floors, tails and count growth | Projection, Tiles, Table, Assembly, Slope, Fixed, Construction |
| Explicit binary matrices and width-eight separation | Matrix, Eight, Syndrome, DetectEight |

`four_conditions` can also be used independently of any sampler. For lower-column calibration `calibrated_reading` and `realize_reading` implement the linear correction when the chain begins with the low-weight ball. Preservation of higher cheap signals in `calibrated` takes detection after adding an arbitrary low-degree polynomial as a hypothesis. The strengthened hitting argument establishing that hypothesis is given on paper.

## Reproduction

See [TRACK93_LEAN_STATUS.md](TRACK93_LEAN_STATUS.md) for the pinned commands and stdout. [PROOF_DRAFT.md](PROOF_DRAFT.md) gives the construction, the finite block estimates and the audit transcript. [Audit.lean](Audit.lean) checks the displayed signatures against elaborated expressions. [verify_track93.py](verify_track93.py) independently checks the source inventory, SHA-256 pins, exact arithmetic, finite examples and scanner controls.

Signature SHA-256 `624797e90698b9225cf1ba369ece45fdc54bbb3713b2141dd1882a579198010f`

Transcript SHA-256 `b2c8c8a6f6f5691662f36ce9a326bb9bcfd1e3d8aedf8e39a97e6757884889ac`

The signature digest covers the UTF-8 text in the following fence including its final LF. The transcript digest covers the concatenated runtime audit and repository foundation check recorded in the proof draft.

### Kernel signatures

```text
@block_price : ∀ {n k r a t red blue : ℕ},
  BlockData n k r a t red blue →
    r + k + 1 < n → ∃ P, Equiv.Perm.sign P = 1 ∧ Detects P r k ∧ 2 * n + k - r - 2 ≤ Tclean P
eventual_price : ∀ (k r a t : ℕ → ℕ) (red blue : ℕ),
  (∀ᶠ (n : ℕ) in Filter.atTop, BlockData n (k n) (r n) (a n) (t n) red blue) →
    (∀ᶠ (n : ℕ) in Filter.atTop, r n + k n + 1 < n) → ∀ᶠ (n : ℕ) in Filter.atTop, priced n (k n) (r n) (family k r n)
eventual_baseline : (∀ᶠ (n : ℕ) in Filter.atTop,
    BlockData n (602 * n / 1000) (3409 * n / 10000) (34085 * n / 100000) (60201 * n / 100000) 99999 999) →
  ∀ᶠ (n : ℕ) in Filter.atTop,
    have P := family (fun j => 602 * j / 1000) (fun j => 3409 * j / 10000) n;
    Equiv.Perm.sign P = 1 ∧
      2 * n + 602 * n / 1000 - 3409 * n / 10000 - 2 ≤ Tclean P ∧ 22611 / 10000 * ↑n - 3 ≤ ↑(Tclean P)
eventual_retained : (∀ᶠ (n : ℕ) in Filter.atTop,
    BlockData n (6332 * n / 10000) (36677 * n / 100000) (366769 * n / 1000000) (6332003 * n / 10000000) 999999 999) →
  ∀ᶠ (n : ℕ) in Filter.atTop,
    have P := family (fun j => 6332 * j / 10000) (fun j => 36677 * j / 100000) n;
    Equiv.Perm.sign P = 1 ∧
      2 * n + 6332 * n / 10000 - 36677 * n / 100000 - 2 ≤ Tclean P ∧ 226643 / 100000 * ↑n - 3 ≤ ↑(Tclean P)
@support_word : ∀ {n : ℕ} (J : Finset (Fin n)), support (word J) = J
@word_support : ∀ {n : ℕ} (w : Cube n), word (support w) = w
@mono_coeff : ∀ {n : ℕ} (J K : Finset (Fin n)), coeff (mon (coords id) K) J = if K = J then 1 else 0
@high_coeff_zero : ∀ {n d : ℕ} {h : Word (Cube n)}, h ∈ Poly n d → ∀ {J : Finset (Fin n)}, d < J.card → coeff h J = 0
@low_degree : ∀ {n d : ℕ} (h : Word (Cube n)), low d h ∈ Poly n d
@low_exact : ∀ {n d : ℕ} {h : Word (Cube n)}, h ∈ Poly n d → low d h = h
@calibrated : ∀ {n d : ℕ} {P : Equiv.Perm (Cube n)} {h : Word (Cube n)},
  (h ∈ Poly n d → ∀ (x : Cube n), corrected d P h x = 0) ∧
    ∀ (X : Finset (Cube n)),
      (∀ g ∈ Poly n d, (∀ x ∈ X, (h + g) x = (h + g) (P x)) → h + g ∈ 1) →
        (∀ x ∈ X, corrected d P h x = 0) → h ∈ Poly n d
degree_dimension : ∀ (n d : ℕ), dim (Poly n d) ≤ ∑ i ∈ Finset.range (d + 1), n.choose i
@green_clique : ∀ {n d : ℕ} {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (x : I → Cube n)
  (f : I → Word (Cube n)),
  (∀ (i : I), f i ∈ Poly n d) →
    (∀ (i j : I), f i (x j) = if i = j then 1 else 0) → Fintype.card I ≤ ∑ j ∈ Finset.range (d + 1), n.choose j
prefix_rank : ∀ (m : ℕ) (w z : ℕ → ℝ) (A : Finset ℕ) (c : ℝ),
  (∀ (i : ℕ), 0 ≤ w i) →
    Antitone w →
      (∀ j ≤ m, ∑ i ∈ Finset.range j, z i ≤ c * ↑(Finset.range j ∩ A).card) →
        ∑ i ∈ Finset.range m, w i * z i ≤ c * ∑ i ∈ Finset.range m ∩ A, w i
@binary_test : ∀ {n : ℕ} {I : Type} (v : I → Cube n), LinearIndependent B v → ∃ φ, ∀ (i : I), φ (v i) = 1
@functional_bound : ∀ {n : ℕ} {I : Type} [inst : Fintype I] (p : I → ℝ),
  prob p →
    ∀ (x : I → Cube n) (A : Finset (Cube n)),
      (LinearIndependent B fun a => ↑a) →
        ∃ q, (avg p fun i => avg p fun j => if x i + x j ∈ A then 1 else 0) ≤ 2 * q * (1 - q) ∧ 2 * q * (1 - q) ≤ 1 / 2
@from_selection : ∀ {l t w u count red blue : ℕ} {p ρ α τ b loss : ℝ} {C : Finset (Cube l)},
  0 < l →
    0 < C.card →
      Slack p ρ α τ red blue l t w u count C.card b loss →
        (∃ Q G, RhoFloor.Track93.Table Q G (Nat.clog 2 (2 * l ^ 2)) t w u count blue b loss ∧ C.card ≤ 2 * G.card) →
          Witness p ρ α τ red blue
baseline_slack : have s := 1469 / 10000;
have b := 1643 / 10000;
(s + (1 - 2 * s) * (2 * b * (1 - b))) * 100000 < 34085 / 100000 * 99999 ∧
  793 / 1000 / 2 * 1000 < (1 - 60201 / 100000) * 999
upgrade_slack : have s := 159537 / 1000000;
have b := 187219 / 1000000;
(s + (1 - 2 * s) * (2 * b * (1 - b))) * 1000000 < 366769 / 1000000 * 999999 ∧
  634 / 1000 * (576 / 1000) * 1000 < (1 - 6332003 / 10000000) * 999
@baseline_construction : ∀ {l t w u count : ℕ} {b : ℝ} {C : Finset (Cube l)} {A : Cube l → Finset (Fin l)}
  {V : Cube l → Finset (Cube l)} {D : Cube l → Finset (Finset (Cube l))},
  0 < l →
    Shape C A V w u count b →
      Budget C D t (793 / 1000 * ↑l) →
        (∀ x ∈ C, ∀ F ⊆ (dirs id (V x)).erase 0, F.card ≤ 1000 * 1000 → F.Nonempty → F ∈ D x) →
          Slack (602 / 1000) (3409 / 10000) (34085 / 100000) (60201 / 100000) 99999 999 l t w u count C.card b
              (793 / 1000 * ↑l / 2) →
            ∀ᶠ (n : ℕ) in Filter.atTop,
              have P := family (fun j => 602 * j / 1000) (fun j => 3409 * j / 10000) n;
              Equiv.Perm.sign P = 1 ∧
                2 * n + 602 * n / 1000 - 3409 * n / 10000 - 2 ≤ Tclean P ∧ 22611 / 10000 * ↑n - 3 ≤ ↑(Tclean P)
@upgrade_construction : ∀ {l t w u count : ℕ} {b : ℝ} {C : Finset (Cube l)} {A : Cube l → Finset (Fin l)}
  {V : Cube l → Finset (Cube l)} {tests : Cube l → Cube l → Finset (Finset (Cube l))},
  0 < l →
    Shape C A V w u (2 * count) b →
      AnchorBudget C V tests t (634 / 1000 * ↑l) →
        (∀ x ∈ C, ∀ T ⊆ V x, T.card ≤ 1000 → 2 ≤ T.card → ∀ a ∈ T, dirs id T ∈ tests x a) →
          Slack (6332 / 10000) (36677 / 100000) (366769 / 1000000) (6332003 / 10000000) 999999 999 l t w u count C.card
              b (634 / 1000 * ↑l * (576 / 1000)) →
            ∀ᶠ (n : ℕ) in Filter.atTop,
              have P := family (fun j => 6332 * j / 10000) (fun j => 36677 * j / 100000) n;
              Equiv.Perm.sign P = 1 ∧
                2 * n + 6332 * n / 10000 - 36677 * n / 100000 - 2 ≤ Tclean P ∧ 226643 / 100000 * ↑n - 3 ≤ ↑(Tclean P)
@swap_change : ∀ {α : Type} [inst : DecidableEq α] [inst_1 : Fintype α] (P : Equiv.Perm α) (a b : α) (f h : Word α),
  (moment f) (h ∘ ⇑(P * Equiv.swap a b)) + (moment f) (h ∘ ⇑P) = (f a + f b) * (h (P a) + h (P b))
@cycle_change : ∀ {α : Type} [inst : DecidableEq α] [inst_1 : Fintype α] (L : List α),
  L.Nodup →
    ∀ (f h : Word α),
      (moment f) (h ∘ ⇑L.formPerm) + (moment f) h = ∑ i ∈ L.toFinset.attach, f ↑i * (h ↑i + h (L.next ↑i ⋯))
@cycle_sign : ∀ {α : Type} [inst : DecidableEq α] [inst_1 : Fintype α] {L : List α},
  L.Nodup → 2 ≤ L.length → Equiv.Perm.sign L.formPerm = -(-1) ^ L.length
@split_even : ∀ {α : Type} [inst : DecidableEq α] [inst_1 : Fintype α] {L : List α} {z x y : α},
  (L ++ [z]).Nodup →
    2 ≤ (L ++ [z]).length →
      x ∉ L ++ [z] →
        y ∉ L ++ [z, x] →
          Equiv.Perm.sign (finish L z x y) = 1 ∧
            ∀ (a : α), a ≠ z → a ≠ y → (finish L z x y) a = (L ++ [z, x, y]).formPerm a
@no_returns : ∀ {n k r : ℕ} {X H : Finset (Cube n)} {P : Equiv.Perm (Cube n)},
  (∀ a ∉ X, a ∉ H → P a = a) →
    ∀ {f h : Word (Cube n)},
      f ∈ Poly n r →
        h ∈ Poly n (k + 1) → r + k + 1 < n → (∀ x ∈ H, f x = 0) → (moment f) (h ∘ ⇑P) = ∑ x ∈ X, f x * (h x + h (P x))
@ball_unique : ∀ {n d : ℕ} {f g : Word (Cube n)},
  f ∈ Poly n d → g ∈ Poly n d → (∀ (J : Finset (Fin n)), J.card ≤ d → f (word J) = g (word J)) → f = g
@cheap_on_parts : ∀ {h : Word (Cube 8)},
  Cheap (Masks 8) 2 h →
    ∀ (a b : B), (∀ x ∈ punctured, h x = if topSplit x = 1 then b else a) → ∀ (x y : Cube 8), h x = h y
eight_detects : Detects (paired topSplit) 3 2
@avg_mono : ∀ {I : Type} [inst : Fintype I] {q : I → ℝ},
  prob q → ∀ {f g : I → ℝ}, (∀ (i : I), f i ≤ g i) → avg q f ≤ avg q g
@avg_const : ∀ {I : Type} [inst : Fintype I] {q : I → ℝ}, prob q → ∀ (c : ℝ), (avg q fun x => c) = c
@avg_add : ∀ {I : Type} [inst : Fintype I] (q f g : I → ℝ), (avg q fun i => f i + g i) = avg q f + avg q g
@square_mass : ∀ {I : Type} [inst : Fintype I] (q : I → ℝ), avg q q = sigma q
@hit_avg : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (q : I → ℝ) (x : I), avg q (hit x) = q x
@four_term_cs : ∀ {I : Type} [inst : Fintype I] {n : ℕ} (x : I → Cube n),
  Function.Injective x → ∀ (q : I → ℝ) (v : Cube n), (avg q fun i => avg q fun j => hit v (x i + x j)) ≤ sigma q
@draw_point : ∀ {I : Type} {n : ℕ} [inst : DecidableEq I] (x : I → Cube n) {d : I → I → ℝ},
  (∀ (i j k : I), d i j + d i k + d j k ≤ 2) →
    (∀ (i j k l : I), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → x i + x j ≠ x k + x l → six d i j k l ≤ 3) →
      ∀ (i j k l : I),
        six d i j k l ≤ 3 + hit i j + hit i k + hit i l + hit j k + hit j l + hit k l + hit (x i + x j) (x k + x l)
@four_draw : ∀ {I : Type} [inst : Fintype I] {q : I → ℝ} {n : ℕ} [DecidableEq I] (x : I → Cube n),
  Function.Injective x →
    ∀ {d : I → I → ℝ},
      (∀ (i j k : I), d i j + d i k + d j k ≤ 2) →
        (∀ (i j k l : I), i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → x i + x j ≠ x k + x l → six d i j k l ≤ 3) →
          prob q → 6 * energy d q ≤ 3 + 7 * sigma q
@combined_bound : ∀ {E α σ : ℝ}, E ≤ (1 + α - σ) / 2 → 6 * E ≤ 3 + 7 * σ → E ≤ 1 / 2 + 7 * α / 20
bits_bijective : Function.Bijective bits
parts_mem : ∀ (g : Word (Cube 8)) (c : B) (x : Cube 8), x ∈ parts g c ↔ x ∈ punctured ∧ g x = c
parts_step : ∀ (g : Word (Cube 8)) (c : B), ∀ x ∈ parts g c, (paired g) x = (parts g c).formPerm x
parts_invariant : ∀ (g : Word (Cube 8)), g ∘ ⇑(paired g) = g ∧ ∀ x ∉ punctured, (paired g) x = x
parts_rank : ∀ (g : Word (Cube 8)),
  (parts g 0).length + (parts g 1).length = 92 →
    (∀ (c : B), 2 ≤ (parts g c).length) →
      Equiv.Perm.sign (paired g) = 1 ∧
        (paired g).support = punctured ∧ punctured.card = 92 ∧ dim (matrix (paired g) punctured 3).range = 90
adversary_cheap : Cheap (Masks 8) 2 adversary ∧ adversary (bits 0) ≠ adversary (bits 3)
eight_blind : (parts adversary 0).length = 78 ∧
  (parts adversary 1).length = 14 ∧
    Equiv.Perm.sign (paired adversary) = 1 ∧
      (paired adversary).support = punctured ∧
        punctured.card = 92 ∧
          dim (matrix (paired adversary) punctured 3).range = 90 ∧
            ∀ f ∈ Poly 8 3, (moment f) (adversary ∘ ⇑(paired adversary)) = 0
eight_other : (parts topSplit 0).length = 71 ∧
  (parts topSplit 1).length = 21 ∧
    Equiv.Perm.sign (paired topSplit) = 1 ∧
      (paired topSplit).support = punctured ∧
        punctured.card = 92 ∧ dim (matrix (paired topSplit) punctured 3).range = 90
@shift_sum : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (q : I → ℝ) (a : I) (s t : ℝ),
  ∑ i, shift q a s t i = s * ∑ i, q i + t
@shift_energy : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {d : I → I → ℝ},
  (∀ (i j : I), d i j = d j i) →
    (∀ (i : I), d i i = 0) →
      ∀ (q : I → ℝ) (a : I) (s t : ℝ), energy d (shift q a s t) = s ^ 2 * energy d q + 2 * s * t * avg q (d a)
matching_count : ∀ (r n cost multiplicity : ℝ),
  0 ≤ r → cost ≤ r * multiplicity → multiplicity ≤ n - r → 4 * cost ≤ n ^ 2
@matching_bound : ∀ {I : Type} [inst : Fintype I] [DecidableEq I] {d : I → I → ℝ},
  (∀ (i j : I), d i j = d j i) →
    (∀ (i : I), d i i = 0) →
      (∀ (T : Finset I), 2 * ∑ i ∈ T, ∑ j ∈ T, d i j ≤ ↑T.card ^ 2) →
        ∀ {q : I → ℝ}, prob q → ∀ {a : I}, (∀ (i : I), q i ≤ q a) → energy d q ≤ (1 + q a - ∑ i, q i ^ 2) / 2
entropy1469 : 6020278 / 10 ^ 7 ≤ entropy (1469 / 10000) ∧ entropy (1469 / 10000) ≤ 6020280 / 10 ^ 7
entropy1643 : 6444979 / 10 ^ 7 ≤ entropy (1643 / 10000) ∧ entropy (1643 / 10000) ≤ 6444981 / 10 ^ 7
entropy3286 : 9134895 / 10 ^ 7 ≤ entropy (1643 / 5000) ∧ entropy (1643 / 5000) ≤ 9134897 / 10 ^ 7
entropy159537 : 6332007 / 10 ^ 7 ≤ entropy (159537 / 1000000) ∧ entropy (159537 / 1000000) ≤ 6332009 / 10 ^ 7
entropy187219 : 6956174 / 10 ^ 7 ≤ entropy (187219 / 1000000) ∧ entropy (187219 / 1000000) ≤ 6956176 / 10 ^ 7
flag_pos : ∀ (p : Prop), 0 ≤ flag p
@union_bound : ∀ {I Ω : Type} [inst : Fintype Ω] (s : Finset I) (bad : I → Ω → Prop) (risk : I → ℝ),
  (∀ i ∈ s, (avg (fair Ω) fun w => flag (bad i w)) ≤ risk i) →
    (avg (fair Ω) fun w => flag (∃ i ∈ s, bad i w)) ≤ ∑ i ∈ s, risk i
@height_count : ∀ {l j : ℕ}, j ≤ l → {w | height w ≤ j}.card = 2 ^ j
@height_prob : ∀ {l j : ℕ}, j ≤ l → (avg (fair (Cube l)) fun w => flag (height w ≤ j)) = 2 ^ j / 2 ^ l
@flat_tail : ∀ {l t j : ℕ},
  0 < l →
    j + t ≤ l →
      ∀ (S : Finset (Cube l)),
        S.card = 2 ^ (l - j) →
          (avg (fair (Lists l)) fun Q => flag (∀ x ∈ S, height (values Q x) > j + t)) ≤
            ↑(2 * l ^ 2) ^ (2 * l ^ 2) / (2 ^ t) ^ l ^ 2
@chance_le : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω] {p q : Ω → Prop}, (∀ (w : Ω), p w → q w) → chance p ≤ chance q
@chance_or : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω] (p q : Ω → Prop),
  (chance fun w => p w ∨ q w) ≤ chance p + chance q
@outside : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω] {p : Ω → Prop}, chance p < 1 → ∃ w, ¬p w
@markov : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω] (f : Ω → ℝ),
  (∀ (w : Ω), 0 ≤ f w) → ∀ {r : ℝ}, 0 < r → (chance fun w => r < f w) ≤ avg (fair Ω) f / r
@bad_fraction : ∀ {Ω I : Type} [inst : Fintype Ω] [Nonempty Ω] (s : Finset I),
  0 < s.card →
    ∀ (p : I → Ω → Prop) {r : ℝ},
      (∀ i ∈ s, chance (p i) ≤ r) → (chance fun w => s.card < 2 * {i ∈ s | p i w}.card) ≤ 2 * r
@volume_failure : ∀ {l : ℕ},
  0 < l →
    ∀ (t : ℕ),
      (chance fun Q => ∃ j ∈ Finset.range (l + 1), 2 ^ (j + t) < {x | score (LQ Q) x ≤ j}.card) ≤ (↑l + 1) / 2 ^ t
@long_zeroes : ∀ {l : ℕ}, 0 < l → ∀ (t : ℕ) (x : Cube l), (chance fun Q => t < l - score (LQ Q) x) ≤ 1 / 2 ^ t
@miss_failure : ∀ {l : ℕ}, 0 < l → ∀ (t : ℕ), (chance fun Q => ¬LocalHit (score (LQ Q)) t) ≤ flatRisk l t
@fixed_table : ∀ {p ρ α τ : ℝ} {red blue : ℕ} {k r a h : ℕ → ℕ},
  Witness p ρ α τ red blue →
    Slope (fun n => ↑(k n)) p →
      Slope (fun n => ↑(r n)) ρ →
        Slope (fun n => ↑(a n)) α →
          Slope (fun n => ↑(h n)) τ → ∀ᶠ (n : ℕ) in Filter.atTop, BlockData n (k n) (r n) (a n) (h n) red blue
fixed_baseline : Witness (602 / 1000) (3409 / 10000) (34085 / 100000) (60201 / 100000) 99999 999 →
  ∀ᶠ (n : ℕ) in Filter.atTop,
    have P := family (fun j => 602 * j / 1000) (fun j => 3409 * j / 10000) n;
    Equiv.Perm.sign P = 1 ∧
      2 * n + 602 * n / 1000 - 3409 * n / 10000 - 2 ≤ Tclean P ∧ 22611 / 10000 * ↑n - 3 ≤ ↑(Tclean P)
fixed_upgrade : Witness (6332 / 10000) (36677 / 100000) (366769 / 1000000) (6332003 / 10000000) 999999 999 →
  ∀ᶠ (n : ℕ) in Filter.atTop,
    have P := family (fun j => 6332 * j / 10000) (fun j => 36677 * j / 100000) n;
    Equiv.Perm.sign P = 1 ∧
      2 * n + 6332 * n / 10000 - 36677 * n / 100000 - 2 ≤ Tclean P ∧ 226643 / 100000 * ↑n - 3 ≤ ↑(Tclean P)
@product_degree : ∀ {n j : ℕ} {P : Space (Cube n)}, Program (Masks n) j P → ∀ (b : ℕ), P ^ b ≤ Poly n (b + j)
@cheap_flat : ∀ {n k : ℕ} {h : Word (Cube n)},
  Cheap (Masks n) k h → ∀ (w : Cube n), ∃ U, Flat n (k + 1) w U ∧ ∀ x ∈ U, h x = h w
@cheap_degree : ∀ {n k : ℕ} {h : Word (Cube n)}, Cheap (Masks n) k h → h ∈ Poly n (k + 1)
@detector_separates : ∀ {n k r : ℕ} {P : Equiv.Perm (Cube n)}, r + 1 < n → Detects P r k → Separated P (n - r - 2) k
@detector_price : ∀ {n k r : ℕ} {P : Equiv.Perm (Cube n)}, r + 1 < n → Detects P r k → 2 * n + k - r - 2 ≤ Tclean P
@greedy_rank : ∀ {n : ℕ} (D : Finset (Cube n)) (w z : Cube n → ℝ) (c : ℝ),
  0 ≤ c →
    (∀ v ∈ D, 0 ≤ w v) →
      (∀ F ⊆ D, ∑ v ∈ F, z v ≤ c * ↑(brank F)) →
        ∃ A ⊆ D, LinearIndepOn B id ↑A ∧ brank D ≤ A.card ∧ ∑ v ∈ D, w v * z v ≤ c * ∑ v ∈ A, w v
@aggregate : ∀ {n : ℕ} {I : Type} [inst : Fintype I] (p : I → ℝ) (f : I → Cube n) (g : Cube n → ℝ)
  (D : Finset (Cube n)), (∀ (i : I), f i ∈ D ∨ g (f i) = 0) → (avg p fun i => g (f i)) = ∑ v ∈ D, mass p f v * g v
@original_collision : ∀ {n : ℕ} {I : Type} [inst : Fintype I] (p : I → ℝ),
  prob p →
    ∀ (x : I → Cube n) (z : Cube n → ℝ) (c : ℝ),
      0 ≤ c →
        z 0 = 0 →
          (∀ F ⊆ (dirs x Finset.univ).erase 0, ∑ v ∈ F, z v ≤ c * ↑(brank F)) →
            energy (fun i j => z (x i + x j)) p ≤ c / 2
@mask_half : ∀ {n : ℕ} {x : Cube n} {T : Finset (Cube n)}, x ∉ T → ∃ a ∈ Masks n, 2 * {y ∈ T | a y = a x}.card ≤ T.card
@isolate : ∀ {n d : ℕ} {x : Cube n} {T : Finset (Cube n)},
  x ∉ T → T.card < 2 ^ d → ∃ f ∈ Poly n d, f x = 1 ∧ ∀ y ∈ T, f y = 0
@evaluation_onto : ∀ {n : ℕ} {T : Finset (Cube n)} (L : ℕ),
  T.card ≤ 2 * L ^ 2 → ∀ (u : Cube n → B), ∃ f ∈ Poly n (Nat.clog 2 (2 * L ^ 2)), ∀ y ∈ T, f y = u y
@log_test_sound : ∀ {z l u : ℚ},
  logTest z l u = true → ↑l ≤ Real.log ((1 + ↑z) / (1 - ↑z)) ∧ Real.log ((1 + ↑z) / (1 - ↑z)) ≤ ↑u
log_two : 693147180 / 10 ^ 9 ≤ Real.log 2 ∧ Real.log 2 ≤ 693147182 / 10 ^ 9
@chain_value : ∀ {α : Type} [inst : DecidableEq α] (L : List α) (y : α),
  (L ++ [y]).Nodup → ∀ (h : Word α), (∀ b ∈ L, h b = h ((L ++ [y]).formPerm b)) → ∀ b ∈ L ++ [y], h b = h y
@even_matching : ∀ {α : Type} [inst : DecidableEq α] [inst_1 : Fintype α] (X H S : Finset α),
  S ⊆ X →
    Disjoint X H →
      2 ≤ H.card →
        H.card ≤ S.card + 1 →
          (X \ S).Nonempty → ∃ P, Equiv.Perm.sign P = 1 ∧ Propagates X H S P ∧ ∀ a ∉ X, a ∉ H → P a = a
@eval_interpolate : ∀ {n d : ℕ} {X : Finset (Cube n)} (u : Word ↥X) (i : ↥X),
  (support ↑i).card ≤ d → interpolate X d u ↑i = u i
@matrix_entry : ∀ {n d : ℕ} {X : Finset (Cube n)} {P : Equiv.Perm (Cube n)},
  d + d < n →
    (∀ x ∈ X, (support x).card ≤ d) →
      (∀ x ∉ X, P x = x) →
        ∀ (u : Word ↥X) (i : ↥X), (matrix P X d) u i = interpolate X d u ↑i + interpolate X d u (P ↑i)
@cycle_const : ∀ {n : ℕ} {L : List (Cube n)},
  L.Nodup → ∀ (g : Word (Cube n)), (∀ i ∈ L, g i = g (L.formPerm i)) → ∀ i ∈ L, ∀ j ∈ L, g i = g j
@two_cycle_rank : ∀ {n d : ℕ} {X : Finset (Cube n)} {P : Equiv.Perm (Cube n)},
  d + d < n →
    (∀ x ∈ X, (support x).card ≤ d) →
      (∀ x ∉ X, P x = x) →
        ∀ (g : Word (Cube n)) (L : B → List (Cube n)),
          (∀ (c : B), (L c).Nodup) →
            (∀ (c : B), L c ≠ []) →
              (∀ (c : B) (x : Cube n), x ∈ L c ↔ x ∈ X ∧ g x = c) →
                (∀ (c : B), ∀ x ∈ L c, P x = (L c).formPerm x) → dim (matrix P X d).range + 2 = X.card
@small_mean : ∀ {n k a : ℕ} {V : Finset (Cube n)} {f : Cube n → Cube n → ℕ} {e : ℝ},
  (∀ T ⊆ V, T.card = k + 1 → ∑ i ∈ T, ∑ j ∈ T, ↑(f i j) ≤ e * ↑T.card ^ 2) →
    e * (↑k + 1) < ↑k * ↑a → SmallAverage V k a f
@weight_mean : ∀ {n k a : ℕ} (V : Finset (Cube n)) (x : Cube n) (U : Finset (Fin n)) (b : ℝ),
  (∀ i ∈ V, (∑ j ∈ U, if i j = 1 then 1 else 0) = ↑U.card * b) →
    (∀ i ∈ V, ∀ j ∈ V, (support (x + i + j)).card = (support x).card + {a ∈ U | i a ≠ j a}.card) →
      (↑(support x).card + ↑U.card * (2 * b * (1 - b))) * (↑k + 1) < ↑k * ↑(a + 1) →
        SmallAverage V k (a + 1) fun i j => (support (x + i + j)).card
@cost_mean : ∀ {n m l k a t : ℕ} (V : Finset (Cube n)) (x : Cube n) (read : Fin m → Cube n →ₗ[B] Cube l)
  (c : Cube l → ℕ) (tail : ℕ),
  m * l + tail = n →
    ∀ (U : Fin m → Finset (Cube l)),
      (∀ i ∈ V, ∀ (j : Fin m), (read j) i ∈ U j) →
        ∀ (loss : ℝ),
          (∀ (j : Fin m), l - c ((read j) x) ≤ t) →
            (∀ (j : Fin m), Collision (U j) (saving c ((read j) x)) (k + 1) loss) →
              (↑tail + ↑m * (↑t + loss)) * (↑k + 1) < ↑k * ↑a →
                SmallAverage V k a fun i y => n - ∑ j, c ((read j) (x + i + y))
@paired_changes : ∀ {I : Type} [inst : DecidableEq I] (X A U : Finset I) (f : I → I) (group : I → ℕ),
  A ⊆ X →
    Set.InjOn f ↑A →
      Disjoint X (Finset.image f A) →
        Disjoint (X ∪ Finset.image f A) U →
          (∀ i ∈ A, group i < group (f i)) →
            A.Nonempty ∨ U.Nonempty →
              have Y := X \ A ∪ Finset.image f A ∪ U;
              Y.card = X.card + U.card ∧ ¬(Y.card = X.card ∧ ∑ i ∈ Y, group i = ∑ i ∈ X, group i)
@mean_distance : ∀ {I : Type} (U : Finset I) (θ : I → ℝ) (b : ℝ),
  ∑ i ∈ U, θ i = ↑U.card * b → ∑ i ∈ U, 2 * θ i * (1 - θ i) ≤ ↑U.card * (2 * b * (1 - b))
@center_hit : ∀ {n : ℕ} {w : Cube n} {k a r b : ℕ} (S H V : Finset (Cube n)),
  (r + b).choose r * 2 ^ k < V.card →
    (∀ i ∈ V, ∀ j ∈ V, i ≠ j → w + i + j ∉ S) →
      (Excludes V r fun i j => a < (support (w + i + j)).card) →
        (Excludes V b fun i j => w + i + j ∈ H) →
          ∀ {U : Set (Cube n)}, Flat n k w U → ∃ y ∈ {x | (support x).card ≤ a ∧ x ∉ H} \ S, y ∈ U
@exclude_total : ∀ {n : ℕ} {V : Finset (Cube n)} {k a : ℕ} (f : Cube n → Cube n → ℕ),
  (∀ T ⊆ V, T.card = k + 1 → ∑ i ∈ T, ∑ j ∈ T.erase i, f i j < T.card * k * a) → Excludes V k fun i j => a ≤ f i j
@projection_step : ∀ {n m l t tail : ℕ} {read : Fin m → Cube n →ₗ[B] Cube l} {rest : Cube n →ₗ[B] Cube tail},
  RhoFloor.Track93.Layout read rest →
    ∀ {c : Cube l → ℕ},
      LocalHit c t →
        ∀ (A : Finset (Fin m)) (U : Space (Fin n)),
          (∀ v ∈ U, ∀ i ∉ A, (read i) v = 0) →
            ∀ (w : Cube n), ∃ v ∈ U, ∑ i ∈ A, c ((read i) (w + v)) + dim U ≤ A.card * (l + t) + tail
@projection_hit : ∀ {n m l t k tail : ℕ} {read : Fin m → Cube n →ₗ[B] Cube l} {rest : Cube n →ₗ[B] Cube tail},
  RhoFloor.Track93.Layout read rest →
    m * l + tail = n →
      ∀ {c : Cube l → ℕ},
        LocalHit c t → ∀ {w : Cube n} {F : Set (Cube n)}, Flat n k w F → ∃ x ∈ F, ∑ i, c ((read i) x) ≤ k + m * t
@block_volume : ∀ {n m l t tail : ℕ} {read : Fin m → Cube n →ₗ[B] Cube l} {rest : Cube n →ₗ[B] Cube tail},
  RhoFloor.Track93.Layout read rest →
    ∀ {c : Cube l → ℕ},
      (∀ (x : Cube l), c x ≤ l) →
        (∀ j ≤ l, {x | c x ≤ j}.card ≤ 2 ^ (j + t)) →
          ∀ (a : ℕ), {x | ∑ i, c ((read i) x) ≤ a}.card ≤ 2 ^ (a + m * t + tail) * (l + 1) ^ m
@insert_clique : ∀ {I : Type} [inst : DecidableEq I] {R : I → I → Prop},
  (∀ ⦃x y : I⦄, R x y → R y x) →
    ∀ {V W : Finset I} {a : I}, a ∈ V → W ⊆ V.erase a → (∀ i ∈ W, R a i) → ∀ {k : ℕ}, Clique R W k → Clique R V (k + 1)
@ramsey : ∀ {I : Type} [DecidableEq I] (R : I → I → Prop),
  (∀ ⦃x y : I⦄, R x y → R y x) →
    ∀ (i j : ℕ) (V : Finset I), (i + j).choose i ≤ V.card → Clique R V (i + 1) ∨ Clique (fun x y => ¬R x y) V (j + 1)
@syndrome_class : ∀ {n k m : ℕ} {w : Cube n} {U : Set (Cube n)},
  Flat n k w U → ∀ (V : Finset (Cube n)), m * 2 ^ k < V.card → ∃ T ⊆ V, m < T.card ∧ ∀ i ∈ T, ∀ j ∈ T, w + i + j ∈ U
@dir_mem : ∀ {I : Type} {n : ℕ} {T : Finset I} (x : I → Cube n) {i j : I}, i ∈ T → j ∈ T → x i + x j ∈ dirs x T
@anchor_rank : ∀ {I : Type} [DecidableEq I] {n : ℕ} (x : I → Cube n) (T R : Finset I) (V : Finset (Cube n)) {a : I},
  a ∈ R → (∀ i ∈ T, ∃ j ∈ R, x i = x j ∨ ∃ v ∈ V, x i = x j + v) → brank (dirs x T) ≤ R.card - 1 + V.card
@affine_size : ∀ {I : Type} [DecidableEq I] {n : ℕ} (x : I → Cube n) (T : Finset I),
  T.Nonempty → brank (dirs x T) ≤ T.card - 1
@pair_count : ∀ {I : Type} [DecidableEq I] {n : ℕ} [Fintype I] (x : I → Cube n),
  Function.Injective x →
    ∀ (T : Finset I) (v : Cube n), v ≠ 0 → ∑ i ∈ T, ∑ j ∈ T, hit v (x i + x j) ≤ 2 * (↑T.card - ↑(brank (dirs x T)))
@set_bound : ∀ {I : Type} [DecidableEq I] {n : ℕ} [Fintype I] (x : I → Cube n),
  Function.Injective x →
    ∀ {z : Cube n → ℝ},
      z 0 = 0 →
        (∀ (v : Cube n), 0 ≤ z v) → Retained x z → ∀ (T : Finset I), 2 * ∑ i ∈ T, ∑ j ∈ T, z (x i + x j) ≤ ↑T.card ^ 2
baseline_margins : Margins (602 / 1000) (60201 / 100000) (1469 / 10000) (1643 / 10000) (793 / 1000) (34085 / 100000)
  (3409 / 10000) (1 / 2) (100000 / 99999) (2 * (1643 / 10000))
retained_margins : Margins (6332 / 10000) (6332003 / 10000000) (159537 / 1000000) (187219 / 1000000) (634 / 1000)
  (366769 / 1000000) (36677 / 100000) (576 / 1000) (1000000 / 999999) (187219 / 1000000)
baseline_floor : ∀ (n : ℕ), 22611 / 10000 * ↑n - 3 ≤ ↑(2 * n + 602 * n / 1000 - 3409 * n / 10000 - 2)
retained_floor : ∀ (n : ℕ), 226643 / 100000 * ↑n - 3 ≤ ↑(2 * n + 6332 * n / 10000 - 36677 * n / 100000 - 2)
@prefix_reading : ∀ {n : ℕ} {X : Finset (Cube n)} {P : Equiv.Perm (Cube n)} (m : ℕ),
  (∀ i < m, (⇑P)^[i] 0 ∈ X) → (fun h => h 0 + h ((⇑P)^[m] 0)) ∈ readings P X
@coefficient_reading : ∀ {n d : ℕ} {X : Finset (Cube n)} {P : Equiv.Perm (Cube n)},
  PrefixBall P X d → ∀ (J : Finset (Fin n)), J.card ≤ d → J.Nonempty → (fun h => coeff h J) ∈ readings P X
@calibrated_reading : ∀ {n d : ℕ} {X : Finset (Cube n)} {P : Equiv.Perm (Cube n)},
  PrefixBall P X d → ∀ x ∈ X, (fun h => corrected d P h x) ∈ readings P X
@realize_reading : ∀ {n r k : ℕ} {X H : Finset (Cube n)} {P : Equiv.Perm (Cube n)},
  Interpolates X H r →
    (∀ x ∉ X, x ∉ H → P x = x) →
      r + k + 1 < n →
        ∀ u ∈ readings P X, ∃ f ∈ Poly n r, (∀ y ∈ H, f y = 0) ∧ ∀ h ∈ Poly n (k + 1), (moment f) (h ∘ ⇑P) = u h
@shared_rows : ∀ {n d a : ℕ} {X H : Finset (Cube n)} (q : Cube n → Word (Cube n)),
  (∀ x ∈ X, (support x).card ≤ a) →
    (∀ x ∈ X, q x ∈ Poly n d ∧ q x x = 1 ∧ ∀ y ∈ H, q x y = 0) →
      have E := fun x => q x * dual a x;
      have F := ∑ x ∈ X, E x;
      F ∈ Poly n (d + a) ∧
        (∀ y ∈ H, F y = 0) ∧
          (∀ x ∈ X, F x = 1) ∧
            ∀ x ∈ X,
              F + E x ∈ Poly n (d + a) ∧
                (∀ (g : Word (Cube n)), (moment F) g + (moment (F + E x)) g = (moment (E x)) g) ∧
                  ∀ y ∈ X, x ≠ y → {w ∈ X | (F + E x) w = 1 ∧ (F + E y) w = 1}.card = X.card - 2
@triangle_from_rank : ∀ {I : Type} {n : ℕ} {x : I → Cube n} {z : Cube n → ℝ},
  Function.Injective x →
    z 0 = 0 →
      (∀ (v : Cube n), 0 ≤ z v) → Retained x z → ∀ (i j k : I), z (x i + x j) + z (x i + x k) + z (x j + x k) ≤ 2
@tetra_from_rank : ∀ {I : Type} {n : ℕ} {x : I → Cube n} {z : Cube n → ℝ},
  Function.Injective x →
    (∀ (v : Cube n), 0 ≤ z v) →
      Retained x z →
        ∀ (i j k l : I),
          i ≠ j →
            i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → x i + x j ≠ x k + x l → six (fun a b => z (x a + x b)) i j k l ≤ 3
@referee_collision : ∀ {I : Type} {n : ℕ} {x : I → Cube n} {z : Cube n → ℝ} [inst : Fintype I],
  Function.Injective x →
    z 0 = 0 →
      (∀ (v : Cube n), 0 ≤ z v) →
        Retained x z → ∀ {q : I → ℝ}, prob q → energy (fun i j => z (x i + x j)) q < 576 / 1000
@joint_zeroes : ∀ {l : ℕ} {I : Type} [inst : Fintype I] (x : I → Cube l),
  Function.Injective x →
    Fintype.card I ≤ 2 * l ^ 2 →
      ∀ (a : I → Fin (l + 1)),
        (avg (fair (Lists l)) fun Q => flag (∀ (i : I), ↑(a i) + height (values Q (x i)) ≤ l)) = (2 ^ ∑ i, ↑(a i))⁻¹
@savings_tail : ∀ {l : ℕ} {I : Type} [inst : Fintype I] (x : I → Cube l),
  Function.Injective x →
    Fintype.card I ≤ 2 * l ^ 2 →
      ∀ (k : ℕ),
        (avg (fair (Lists l)) fun Q => flag (k ≤ ∑ i, (l - height (values Q (x i))))) ≤
          (↑l + 1) ^ Fintype.card I / 2 ^ k
@count_mean : ∀ {l : ℕ}, 0 < l → ∀ j ≤ l, (avg (fair (Lists l)) fun Q => ↑{x | height (values Q x) ≤ j}.card) = 2 ^ j
@support_injective : ∀ {n : ℕ}, Function.Injective support
@mono_value : ∀ {n : ℕ} (J : Finset (Fin n)) (w : Cube n), mon (coords id) J w = if J ⊆ support w then 1 else 0
@dual_degree : ∀ {n a : ℕ} (x : Cube n), dual a x ∈ Poly n a
@dual_value : ∀ {n a : ℕ} (x w : Cube n), (support w).card ≤ a → dual a x w = if x = w then 1 else 0
@first_one : ∀ {n d l : ℕ} (Q : Fin l → Word (Cube n)),
  (∀ (i : Fin l), Q i ∈ Poly n d) →
    ∀ (x : Cube n), ∃ f ∈ Poly n d, f x = 1 ∧ ∀ (w : Cube n), f w = 1 → score Q x ≤ score Q w
@block_product : ∀ {n d l m : ℕ} (Q : Fin m → Fin l → Word (Cube n)),
  (∀ (i : Fin m) (j : Fin l), Q i j ∈ Poly n d) →
    ∀ (x : Cube n), ∃ q ∈ Poly n (d * m), q x = 1 ∧ ∀ (w : Cube n), q w = 1 → ∑ i, score (Q i) x ≤ ∑ i, score (Q i) w
@tagless : ∀ {n r d a : ℕ} {X H : Finset (Cube n)},
  (∀ x ∈ X, (support x).card ≤ a) →
    (∀ x ∈ X, ∃ q ∈ Poly n d, q x = 1 ∧ ∀ y ∈ H, q y = 0) →
      d + a ≤ r →
        Interpolates X H r ∧
          ∃ F ∈ Poly n r,
            (∀ y ∈ H, F y = 0) ∧
              (∀ x ∈ X, F x = 1) ∧
                ∀ x ∈ X,
                  ∃ E ∈ Poly n r,
                    (∀ y ∈ H, E y = 0) ∧
                      (∀ (w : Cube n), (support w).card ≤ a → E w = if x = w then 1 else 0) ∧
                        (∀ w ∈ X, (F + E) w = if x = w then 0 else 1) ∧
                          ∃ f ∈ Poly n r, f x = 1 ∧ (∀ y ∈ H, f y = 0) ∧ ∀ (w : Cube n), f w = 1 → support x ⊆ support w
@dense_overlap : ∀ {n : ℕ} {X : Finset (Cube n)} {x y : Cube n},
  x ∈ X → y ∈ X → x ≠ y → ((X.erase x).erase y).card = X.card - 2
@four_conditions : ∀ {n r k : ℕ} {X H S : Finset (Cube n)},
  S ⊆ X →
    Disjoint X H →
      2 ≤ H.card →
        H.card ≤ S.card + 1 →
          (X \ S).Nonempty →
            (∀ (w : Cube n) (U : Set (Cube n)), Flat n (k + 1) w U → ∃ y ∈ H, y ∈ U) →
              (∀ w ∈ S, ∀ (U : Set (Cube n)), Flat n (k + 1) w U → ∃ b ∈ X \ S, b ∈ U) →
                Interpolates X H r →
                  r + k + 1 < n → ∃ P, Equiv.Perm.sign P = 1 ∧ Detects P r k ∧ 2 * n + k - r - 2 ≤ Tclean P
@push_mass : ∀ {I : Type} [inst : Fintype I] {n : ℕ} (p : I → ℝ),
  prob p →
    ∀ (x : I → Cube n) (V : Finset (Cube n)),
      (∀ (i : I), x i ∈ V) →
        (prob fun y => mass p x ↑y) ∧
          ∀ (z : Cube n → ℝ), energy (fun a b => z (x a + x b)) p = energy (fun a b => z (↑a + ↑b)) fun y => mass p x ↑y
@uniform_avg : ∀ {I : Type} (s : Finset I),
  s.Nonempty →
    (prob fun x => 1 / ↑s.card) ∧
      ∀ (f : I → I → ℝ), (energy (fun i j => f ↑i ↑j) fun x => 1 / ↑s.card) = (∑ i ∈ s, ∑ j ∈ s, f i j) / ↑s.card ^ 2
@original_saving : ∀ {l : ℕ} (U : Finset (Cube l)) {z : Cube l → ℝ},
  z 0 = 0 →
    ∀ (b : ℕ) {γ : ℝ},
      0 ≤ γ → (∀ F ⊆ (dirs id U).erase 0, F.card ≤ b * b → ∑ v ∈ F, z v ≤ γ * ↑(brank F)) → Collision U z b (γ / 2)
@retained_saving : ∀ {l : ℕ} (U : Finset (Cube l)) {z : Cube l → ℝ},
  z 0 = 0 →
    (∀ (v : Cube l), 0 ≤ z v) →
      ∀ (b : ℕ) {γ : ℝ},
        0 < γ →
          (∀ T ⊆ U, T.card ≤ b → ∑ v ∈ dirs id T, z v ≤ γ * ↑(brank (dirs id T))) → Collision U z b (γ * (576 / 1000))
@local_mean : ∀ {I : Type} {l : ℕ} (V : Finset I),
  V.Nonempty →
    ∀ (x : I → Cube l) (U : Finset (Cube l)),
      (∀ i ∈ V, x i ∈ U) →
        ∀ {z : Cube l → ℝ} {loss : ℝ}, Collision U z V.card loss → ∑ i ∈ V, ∑ j ∈ V, z (x i + x j) ≤ loss * ↑V.card ^ 2
@rank_failure : ∀ {l : ℕ} {γ : ℝ} (x : Cube l) (D : Finset (Finset (Cube l))),
  (∀ F ∈ D, F.card ≤ 2 * l ^ 2) → 0 ≤ γ → chance (excess D γ x) ≤ riskSum D γ
@select_table : ∀ {l t w u count blue : ℕ} {b loss : ℝ} {C : Finset (Cube l)} {A : Cube l → Finset (Fin l)}
  {V : Cube l → Finset (Cube l)} {raw : ℕ} {R : ℝ},
  0 < l →
    Shape C A V w u raw b →
      ∀ (reject : Cube l → Lists l → Prop),
        (∀ x ∈ C, chance (reject x) ≤ R) →
          flatRisk l t + ((↑l + 1) / 2 ^ t + (1 / 2 ^ t + 2 * (1 / 2 ^ t + R))) < 1 →
            (∀ x ∈ C,
                ∀ (Q : Lists l),
                  ¬reject x Q → ∃ W ⊆ V x, count ≤ W.card ∧ Collision W (saving (score (LQ Q)) x) (blue + 1) loss) →
              ∃ Q G, RhoFloor.Track93.Table Q G (Nat.clog 2 (2 * l ^ 2)) t w u count blue b loss ∧ C.card ≤ 2 * G.card
@select_original : ∀ {l t w u count blue : ℕ} {b γ : ℝ} {C : Finset (Cube l)} {A : Cube l → Finset (Fin l)}
  {V : Cube l → Finset (Cube l)} {D : Cube l → Finset (Finset (Cube l))},
  0 < l →
    Shape C A V w u count b →
      0 ≤ γ →
        Budget C D t γ →
          (∀ x ∈ C, ∀ F ⊆ (dirs id (V x)).erase 0, F.card ≤ (blue + 1) * (blue + 1) → F.Nonempty → F ∈ D x) →
            ∃ Q G, RhoFloor.Track93.Table Q G (Nat.clog 2 (2 * l ^ 2)) t w u count blue b (γ / 2) ∧ C.card ≤ 2 * G.card
@select_retained : ∀ {l t w u count blue : ℕ} {b γ : ℝ} {C : Finset (Cube l)} {A : Cube l → Finset (Fin l)}
  {V : Cube l → Finset (Cube l)} {tests : Cube l → Cube l → Finset (Finset (Cube l))},
  0 < l →
    0 < count →
      Shape C A V w u (2 * count) b →
        0 < γ →
          AnchorBudget C V tests t γ →
            (∀ x ∈ C, ∀ T ⊆ V x, T.card ≤ blue + 1 → 2 ≤ T.card → ∀ a ∈ T, dirs id T ∈ tests x a) →
              ∃ Q G,
                RhoFloor.Track93.Table Q G (Nat.clog 2 (2 * l ^ 2)) t w u count blue b (γ * (576 / 1000)) ∧
                  C.card ≤ 2 * G.card
@prob_compact : ∀ {I : Type} [inst : Fintype I], IsCompact {q | prob q}
@stationary : ∀ {I : Type} [inst : Fintype I] {d : I → I → ℝ} {q : I → ℝ},
  (∀ (i j : I), d i j = d j i) →
    (∀ (i : I), d i i = 0) →
      prob q → (∀ (p : I → ℝ), prob p → energy d p ≤ energy d q) → ∀ {a : I}, 0 < q a → avg q (d a) = energy d q
@triangle_optimal : ∀ {I : Type} [inst : Fintype I] {d : I → I → ℝ} {q : I → ℝ},
  (∀ (i j : I), d i j = d j i) →
    (∀ (i : I), d i i = 0) →
      (∀ (i j : I), 0 ≤ d i j) →
        (∀ (i j k : I), d i j + d i k + d j k ≤ 2) →
          prob q →
            ∀ {a : I},
              avg q (d a) = energy d q → 0 < energy d q → q a ≤ 1 / 2 ∧ energy d q ≤ 2 * (1 - q a) ^ 2 / (3 - 4 * q a)
@strict_limit : ∀ {E α : ℝ}, α ≤ 1 / 2 → E ≤ 1 / 2 + 7 * α / 20 → E ≤ 2 * (1 - α) ^ 2 / (3 - 4 * α) → E < 576 / 1000
@weighted_collision : ∀ {I : Type} [inst : Fintype I] {d : I → I → ℝ} {q : I → ℝ} {n : ℕ} (x : I → Cube n),
  Function.Injective x →
    (∀ (i j : I), d i j = d j i) →
      (∀ (i : I), d i i = 0) →
        (∀ (i j : I), 0 ≤ d i j) →
          (∀ (T : Finset I), 2 * ∑ i ∈ T, ∑ j ∈ T, d i j ≤ ↑T.card ^ 2) →
            (∀ (i j k : I), d i j + d i k + d j k ≤ 2) →
              (∀ (i j k l : I),
                  i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → x i + x j ≠ x k + x l → six d i j k l ≤ 3) →
                prob q → energy d q < 576 / 1000
@slope_add : ∀ {f g : ℕ → ℝ} {p q : ℝ}, Slope f p → Slope g q → Slope (fun n => f n + g n) (p + q)
@slope_mul : ∀ {f : ℕ → ℝ} {p : ℝ}, Slope f p → ∀ (v : ℝ), Slope (fun n => f n * v) (p * v)
slope_const : ∀ (a : ℝ), Slope (fun x => a) 0
slope_floor : ∀ (a b : ℕ), 0 < b → Slope (fun n => ↑(a * n / b)) (↑a / ↑b)
@slope_compare : ∀ {f g : ℕ → ℝ} {p q : ℝ}, Slope f p → Slope g q → p < q → ∀ᶠ (n : ℕ) in Filter.atTop, f n < g n
@slope_blocks : ∀ {l : ℕ}, 0 < l → Slope (fun n => ↑(n / l)) (1 / ↑l) ∧ Slope (fun n => ↑(n % l)) 0
@volume_growth : ∀ {p : ℝ} {l G t : ℕ} {τ : ℕ → ℕ},
  0 < l →
    0 < G →
      Slope (fun n => ↑(τ n)) p →
        (p + 1 / ↑l * ↑t + 0) * Real.log 2 + 1 / ↑l * Real.log (↑l + 1) < 1 / ↑l * Real.log ↑G →
          ∀ᶠ (n : ℕ) in Filter.atTop, 2 ^ (τ n + n / l * t + n % l) * (l + 1) ^ (n / l) ≤ G ^ (n / l)
@sample_growth : ∀ {p : ℝ} {l M count : ℕ} {k : ℕ → ℕ},
  0 < l →
    0 < count →
      0 < M →
        Slope (fun n => ↑(k n)) p →
          0 + (p + 0) * Real.log 2 < 1 / ↑l * Real.log ↑count →
            ∀ᶠ (n : ℕ) in Filter.atTop, M * 2 ^ (k n + 1) < count ^ (n / l)
@affine_add : ∀ {n : ℕ} {a : Word (Cube n)}, a ∈ Masks n → ∀ (x y : Cube n), a (x + y) = a x + a y + a 0
@short_zero : ∀ {l : ℕ}, l ≤ 3 → ∀ (v : Fin 8 → Cube l), ∃ T, 0 ∉ T ∧ (T.card = 2 ∨ T.card = 3) ∧ ∑ i ∈ T, v i = 0
@word_insert : ∀ {n : ℕ} {i : Fin n} {T : Finset (Fin n)}, i ∉ T → word (insert i T) = word {i} + word T
@linear_part : ∀ {n : ℕ} {a : Word (Cube n)},
  a ∈ Masks n → ∀ (T : Finset (Fin n)), ∑ i ∈ T, (a (word {i}) + a 0) = a (word T) + a 0
@flat_pair_or_triple : ∀ {h : Word (Cube 8)},
  Cheap (Masks 8) 2 h → ∀ (w : Cube 8), ∃ T, 0 ∉ T ∧ (T.card = 2 ∨ T.card = 3) ∧ h (w + word T) = h w
@score_many : ∀ {n l m tail : ℕ} (e : Order m l tail n) (Q : Fin l → Word (Cube l)) (x : Cube n),
  cost (many e Q) x = ∑ i, score Q ((readBlock e i) x)
@score_cap : ∀ {l : ℕ} (Q : Fin l → Word (Cube l)) (x : Cube l), score Q x ≤ l
@tiled_exclusion : ∀ {n l m d t k a τ w u count red blue tail : ℕ} {loss b : ℝ} {Q : Fin l → Word (Cube l)}
  {G : Finset (Cube l)},
  RhoFloor.Track93.Table Q G d t w u count blue b loss →
    ∀ (e : Order m l tail n),
      m * l + tail = n →
        (red + blue).choose red * 2 ^ (k + 1) < count ^ m →
          (↑(m * w) + ↑(m * u) * (2 * b * (1 - b))) * (↑red + 1) < ↑red * ↑(a + 1) →
            (↑tail + ↑m * (↑t + loss)) * (↑blue + 1) < ↑blue * ↑(n - τ) →
              ∀ x ∈ tiles e fun x => G,
                ∃ V,
                  (red + blue).choose red * 2 ^ (k + 1) < V.card ∧
                    (∀ i ∈ V, ∀ j ∈ V, i ≠ j → x + i + j ∉ tiles e fun x => G) ∧
                      (SmallAverage V red (a + 1) fun i j => (support (x + i + j)).card) ∧
                        SmallAverage V blue (n - τ) fun i j => n - cost (many e Q) (x + i + j)
@two_words : ∀ {n k : ℕ} {H : Finset (Cube n)},
  0 < n → (∀ (w : Cube n) (U : Set (Cube n)), Flat n (k + 1) w U → ∃ x ∈ U, x ∈ H) → 2 ≤ H.card
@tile_data : ∀ {n l m d t k r a τ w u count red blue tail : ℕ} {loss b : ℝ} {Q : Fin l → Word (Cube l)}
  {G : Finset (Cube l)},
  RhoFloor.Track93.Table Q G d t w u count blue b loss →
    m * l + tail = n →
      0 < m →
        0 < n →
          2 ^ (τ + m * t + tail) * (l + 1) ^ m ≤ G.card ^ m →
            (red + blue).choose red * 2 ^ (k + 1) < count ^ m →
              k + 1 + m * t ≤ τ →
                τ < m * (l - t) →
                  d * m + a ≤ r →
                    m * w ≤ a →
                      (↑(m * w) + ↑(m * u) * (2 * b * (1 - b))) * (↑red + 1) < ↑red * ↑(a + 1) →
                        (↑tail + ↑m * (↑t + loss)) * (↑blue + 1) < ↑blue * ↑(n - τ) → BlockData n k r a τ red blue
@pattern_read : ∀ {I : Type} {m : ℕ} (t : Fin m → I) (i : Fin m), t (pattern t i) = t i
@pattern_count : ∀ {I : Type} [inst : Fintype I] {m : ℕ} (p : Fin m → Fin m),
  {t | pattern t = p}.card ≤ Fintype.card I ^ (Finset.image p Finset.univ).card
@moment_tail : ∀ {I Ω : Type} [inst : Fintype I] [inst_1 : Fintype Ω] {m : ℕ} {p : ℝ} {q : Ω → ℝ} {u : I → Ω → ℝ},
  0 ≤ p →
    p ≤ 1 →
      prob q →
        (∀ (i : I) (w : Ω), u i w = 0 ∨ u i w = 1) →
          (∀ (i : I), avg q (u i) = p) →
            IndependentMoments q u p m →
              Even m →
                1 ≤ ↑(Fintype.card I) * p →
                  (avg q fun w => if ∑ i, u i w = 0 then 1 else 0) ≤ ↑m ^ m / (↑(Fintype.card I) * p) ^ (m / 2)
@pieces : ∀ {m l n a : ℕ} (e : Order m l a n), RhoFloor.Track93.Layout (readBlock e) (readTail e)
@read_pack : ∀ {m l n a : ℕ} (e : Order m l a n) (v : Fin m → Cube l) (i : Fin m), (readBlock e i) (pack e v) = v i
@tile_weight : ∀ {m l n a : ℕ} (e : Order m l a n) (x : Cube n),
  (support x).card = ∑ i, (support ((readBlock e i) x)).card + (support ((readTail e) x)).card
@tile_size : ∀ {m l n a : ℕ} (e : Order m l a n) (A : Fin m → Finset (Cube l)), (tiles e A).card = ∏ i, (A i).card
@tile_mem : ∀ {m l n a : ℕ} {e : Order m l a n} {A : Fin m → Finset (Cube l)} {x : Cube n},
  x ∈ tiles e A → (∀ (i : Fin m), (readBlock e i) x ∈ A i) ∧ (readTail e) x = 0
@lift_degree : ∀ {m l n d a : ℕ} (e : Order m l a n) (i : Fin m) {f : Word (Cube l)},
  f ∈ Poly l d → f ∘ ⇑(readBlock e i) ∈ Poly n d
@position_sum : ∀ {m l n a : ℕ} {R : Type} [inst : AddCommMonoid R] (e : Order m l a n) (A : Fin m → Finset (Fin l))
  (f : Fin n → R), ∑ j ∈ positions e A, f j = ∑ i, ∑ j ∈ A i, f (e (Sum.inl (i, j)))
@positions_weight : ∀ {m l n a : ℕ} (e : Order m l a n) (A : Fin m → Finset (Fin l)) (x u v : Cube n),
  (readTail e) x = 0 →
    (readTail e) u = 0 →
      (readTail e) v = 0 →
        (∀ (i : Fin m),
            (support ((readBlock e i) x + (readBlock e i) u + (readBlock e i) v)).card =
              (support ((readBlock e i) x)).card + {j ∈ A i | (readBlock e i) u j ≠ (readBlock e i) v j}.card) →
          (support (x + u + v)).card = (support x).card + {j ∈ positions e A | u j ≠ v j}.card
@fair_prob : ∀ {X : Type} [inst : Fintype X] [Nonempty X], prob (fair X)
@fair_avg : ∀ {X : Type} [inst : Fintype X] (f : X → ℝ), avg (fair X) f = (↑(Fintype.card X))⁻¹ * ∑ i, f i
@fair_translate : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : AddCommGroup X]
  [inst_3 : AddCommGroup Y] (v : X →+ Y), Function.Surjective ⇑v → ∀ (g : Y → ℝ), avg (fair X) (g ∘ ⇑v) = avg (fair Y) g
@fair_product : ∀ {Y I : Type} [inst : Fintype Y] [inst_1 : Fintype I] [inst_2 : DecidableEq I] (f : I → Y → ℝ),
  (avg (fair (I → Y)) fun y => ∏ i, f i (y i)) = ∏ i, avg (fair Y) (f i)
@eval_fair : ∀ {I : Type} [inst : Fintype I] {l : ℕ} (x : I → Cube l),
  Function.Injective x →
    Fintype.card I ≤ 2 * l ^ 2 →
      ∀ (f : I → Cube l → ℝ), (avg (fair (Lists l)) fun Q => ∏ i, f i (values Q (x i))) = ∏ i, avg (fair (Cube l)) (f i)
@single_fair : ∀ {l : ℕ},
  0 < l → ∀ (x : Cube l) (g : Cube l → ℝ), (avg (fair (Lists l)) fun Q => g (values Q x)) = avg (fair (Cube l)) g
@independent_values : ∀ {I : Type} {l m : ℕ} (x : I → Cube l),
  Function.Injective x →
    0 < l →
      m ≤ 2 * l ^ 2 →
        ∀ (g : Cube l → ℝ) (p : ℝ), IndependentMoments (fair (Lists l)) (fun i Q => g (values Q (x i))) p m
```
