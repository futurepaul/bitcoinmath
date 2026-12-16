# Track 98 · Seam 18D

The entry point is `RhoFloor.Track98.track98_master_capstone` in [Track98.lean](../../../RhoFloor/Frontier/Track98.lean). Its 97 conjuncts are the full types of the public component theorems in source order within each alphabetically ordered module. The proof supplies each named constant once. [PROOF_DRAFT.md](PROOF_DRAFT.md) gives the reductions, finite models and remaining hypotheses. [TRACK98_LEAN_STATUS.md](TRACK98_LEAN_STATUS.md) records the local checks.

## What the conclusions mean

* **Matching keys.** Under the priced replay contract, each exact failure has a description using at most `L − A` bits. A missing output of the padded decoder satisfies the clean bound `s + 2N − 1 − d`, the vector MC bound `s + N` and local hardness for every nonzero mask. The costs are the minima from Track 67, including arbitrary restored scratch. The decoder acts on an integer payload with implicit zero padding. All branch information must be included in that payload.
* **Selection.** Given the missing doubled output of a primary minimum, `from_doubling` produces the common key and the bounds in one theorem. The comparison is independent of the query. The class containments and polynomial resource claims are conditional. The selector equivalence is for the strengthened local target and uses two explicit closure hypotheses. The tree lemma implements an upward preimage search with a specified oracle. For N = 2^⌊m/(3a)⌋, `padding_rate` bounds the Stage 1 width by 2⌊m/3⌋ + 9. The finite model `selector_E_witness` embeds the first 32 coordinates in 36 at a = 1 and N = 4096.
* **Labels and charts.** The finite results include the weighted assignment argument, the Moore kernel, the determinant and rank repair, the joint syndrome equivalence, a clean-cost theorem for the hit and interpolation contract, and a real entropy root. A radius estimate and this contract give the leading coefficient in `[2.5458156094, 2.5458156096]`. Deterministic generation of successful global bases remains open.
* **Transport.** Common indicators require a **proper** flat, `0 ≤ m < N`. The cost counts `N − m − 1` products per indicator. Subfield scaling, the cubic derivative, the sign of inversion and the fixed-set rule for a conjugated guard are separate results.

The Lean library proves finite reductions. It does not construct a polynomial-time encoder and decoder for the entire 17A key family or formalize a uniform machine model. The `Replay` hypothesis includes actual reconstruction on each failing key. It must be supplied for a particular implementation. The analytic input to the constant-degree bias estimate and the probabilistic existence arguments also remain paper inputs. No deterministic polynomial-time avoidance, complexity separation or unconditional cryptographic impossibility is claimed.

## Read-only basis

Stage 1 is commit `4d59e3424553cf1ca67c72e2551c1438ecde4cc2`. The verifier checks both files before running its own replays.

| Relative to the blueprint directory | SHA-256 |
|---|---|
| [SEAM_REPORT.md](../../blueprints/seam_18d_polykey_derandomization/SEAM_REPORT.md) | `d3b9ea9bebcd3a93fafa011ab1e538812cb35a2c224cbf1ce8beb58cd553febc` |
| [probe_seam18d.py](../../blueprints/seam_18d_polykey_derandomization/probe_seam18d.py) | `3e62754348fdb7f305e21c89647345db4af20b344837be3ee300863dc32e4f35` |

The formal contract incorporates the three referee corrections. A shear consumes one **triple**, hence `2A + 3 ≤ 20A`. A vertical fiber supplies a single Bernoulli indicator with mean `|Yᵤ|/q`. Independence is applied to distinct unconditioned inputs only. The transported indicator uses a positive number of defining equations.

## Reading the signatures

The following output comes from the elaborator using the capstone proof constants. For each constant `n`, the driver prints the constant and its uninstantiated type at width 120. The notation can suppress implicit information. [Audit.lean](Audit.lean) separately pins the hash of the full constructor representation of each kernel expression. This detects changes even when the displayed type omits the changed argument.

```lean
import Lean
import RhoFloor.Frontier.Track98
open Lean Meta
set_option pp.maxSteps 500000 in
set_option pp.deepTerms true in
run_meta do
  let info ← getConstInfo `RhoFloor.Track98.track98_master_capstone
  let some body := info.value? true | throwError "Missing proof"
  let mut todo := #[body]
  while !todo.isEmpty do
    let pf := todo.back!
    todo := todo.pop
    if pf.isAppOfArity ``And.intro 4 then
      todo := (todo.push pf.appArg!).push pf.appFn!.appArg!
    else
      let .const n _ := pf | throwError "Expected component"
      let ci ← getConstInfo n
      let e := Lean.mkConst n (ci.levelParams.map Lean.mkLevelParam)
      let fmt := f!"{← ppExpr e} : {← ppExpr ci.type}"
      IO.println (fmt.pretty 120)
```

### Verbatim stdout

```text
@RhoFloor.Track98.projected_interpolation : ∀ {K Y I : Type} [inst : Field K] [inst_1 : Fintype I] (nodes : I ↪ K)
  (project : K → Y),
  Function.Surjective project →
    ∀ (target : I → Y), ∃ p, p.degree < ↑(Fintype.card I) ∧ ∀ (i : I), project (Polynomial.eval (nodes i) p) = target i
@RhoFloor.Track98.local_inputs : ∀ {n s d : ℕ} (P : Equiv.Perm (RhoFloor.Track67.Cube n)),
  RhoFloor.Track98.LocalHard P s d →
    ∀ (c : Fin n → RhoFloor.Track67.B),
      c ≠ 0 →
        ∀ (x : RhoFloor.Track67.Cube n) (K : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube n)),
          d ≤ Module.finrank RhoFloor.Track67.B ↥K →
            ∀ (emb : RhoFloor.Track67.Cube d → RhoFloor.Track67.Cube n)
              (back : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube d),
              Function.LeftInverse back emb →
                (∀ (i : Fin d), RhoFloor.Track67.coords back i ∈ RhoFloor.Track67.inputs n) →
                  (∀ v ∈ K, x + v ∈ Set.range emb) →
                    ¬RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs d) s fun t => ∑ i, c i * P (emb t) i
@RhoFloor.Track98.from_doubling : ∀ {n s d L a : ℕ} {A X : Type} [inst : LinearOrder A] [inst_1 : LinearOrder X]
  [Fintype A] [Fintype X],
  2 ≤ n →
    0 < a →
      ∀ (family : RhoFloor.Track98.Bits L → Equiv.Perm (RhoFloor.Track67.Cube n)) (read : ℕ → RhoFloor.Track98.Bits L),
        RhoFloor.Track98.Replay family read a s d →
          (∀ (z : RhoFloor.Track98.Bits L) (x : RhoFloor.Track67.Cube n), (family z) x ≠ x) →
            (∀ (z : RhoFloor.Track98.Bits L), Function.Involutive ⇑(family z)) →
              ∀ (dom : X ≃ RhoFloor.Track98.Bits (L - 1)) (cod : X × Bool ≃ RhoFloor.Track98.Bits L) (C : X → X × Bool),
                (∀ (x : X), cod (C x) = RhoFloor.Track98.decoder read (dom x)) →
                  ∀ (out : A → X × List Bool) (p : A),
                    (∀ (q : A), p ≤ q) →
                      (out p).2.length = L - 1 →
                        out p ∉ Set.range (RhoFloor.Track98.doubled C (L - 1)) →
                          ∃ j x b,
                            RhoFloor.Track98.Valid C (out p) (↑j) x ∧
                              (∀ (q : A) (i : Fin (L - 1 + 1)) (y : X),
                                  RhoFloor.Track98.Valid C (out q) (↑i) y →
                                    RhoFloor.Track98.chain p j x ≤ RhoFloor.Track98.chain q i y) ∧
                                List.drop (↑j) (out p).2 = b :: List.drop (↑j + 1) (out p).2 ∧
                                  have P := family (cod (x, b));
                                  Equiv.Perm.sign P = 1 ∧
                                    Function.Involutive ⇑P ∧
                                      s + 2 * n - 1 - d ≤ RhoFloor.Track67.Tclean P ∧
                                        s + n ≤ RhoFloor.Track67.MC ⇑P ∧
                                          RhoFloor.Track98.LocalHard P s d ∧
                                            ∀ (u : RhoFloor.Track67.Cube n), (Equiv.symm P) u = P u
RhoFloor.Track98.conversion_model : ∃ dom cod C y,
  (∀ (x : RhoFloor.Track98.Bits 7), cod (C x) = RhoFloor.Track98.decoder (fun x => 0) (dom x)) ∧
    y.2.length = 8 - 1 ∧ y ∉ Set.range (RhoFloor.Track98.doubled C (8 - 1))
RhoFloor.Track98.description_exact : ∀ (n s : ℕ),
  ∑ i ∈ Finset.range s, 2 * (n + i + 1) + (n + s + 1) = RhoFloor.Track98.description n s
@RhoFloor.Track98.enumeration : ∀ {n s : ℕ},
  0 < n →
    n ≤ s →
      s ^ 2 ≤ RhoFloor.Track98.description n s ∧
        RhoFloor.Track98.description n s ≤ 7 * s ^ 2 ∧
          s ^ 2 ≤ RhoFloor.Track98.budget n s ∧
            RhoFloor.Track98.budget n s ≤ 15 * s ^ 2 ∧
              2 ^ s ^ 2 ≤ 2 ^ RhoFloor.Track98.description n s ∧ 2 ^ RhoFloor.Track98.description n s ≤ 2 ^ (7 * s ^ 2)
@RhoFloor.Track98.triple_capacity : ∀ {a n : ℕ}, 0 < a → 2 * a + 3 ≤ 20 * a ∧ 32 * a ≤ RhoFloor.Track98.capacity n a
@RhoFloor.Track98.key_growth : ∀ {n s w : ℕ},
  0 < n →
    n ≤ s →
      n ≤ 2 * w →
        w ≤ 2 * n →
          128 * n * s ^ 4 ≤ RhoFloor.Track98.keyLength n (RhoFloor.Track98.budget n s) w ∧
            RhoFloor.Track98.keyLength n (RhoFloor.Track98.budget n s) w ≤ 270336 * n * s ^ 4
RhoFloor.Track98.rejection_factor : (1 - 0.49 / 2) / 0.8 + 1e-3 / 0.8 ^ 2 = 0.9453125 ∧ 0.9453125 < 1
RhoFloor.Track98.rejection_recurrence : ∀ (p : ℕ → ℚ),
  p 0 ≤ 1 → p 1 ≤ 0.8 → (∀ (i : ℕ), p (i + 2) ≤ (1 - 0.49 / 2) * p (i + 1) + 1e-3 * p i) → ∀ (m : ℕ), p m ≤ 0.8 ^ m
@RhoFloor.Track98.error_lists : ∀ {a : ℕ}, 0 < a → ∑ j ∈ Finset.range (a / 4 + 1), (16 * a).choose j < 2 ^ (2 * a)
@RhoFloor.Track98.pair_interval : ∀ {x y m : ℕ}, x < y → y < m → RhoFloor.Track98.pairRank x y < m.choose 2
RhoFloor.Track98.pair_bijection : ∀ (m t : ℕ),
  t < m.choose 2 → ∃! p, p.1 < p.2 ∧ p.2 < m ∧ RhoFloor.Track98.pairRank p.1 p.2 = t
@RhoFloor.Track98.pair_width : ∀ {x y n : ℕ}, x < y → y < 2 ^ n → RhoFloor.Track98.pairRank x y < 2 ^ (2 * n - 1)
@RhoFloor.Track98.heavy_saving : ∀ {n a header record cap raw L : ℕ},
  16 * a ≤ cap * n →
    4 * record + 4 ≤ n → header ≤ 2 * a → raw + cap * (n / 2) = L → header + cap * record + raw + 2 * a ≤ L
@RhoFloor.Track98.few_saving : ∀ {a cap lost err extra raw L : ℕ},
  0 < a →
    4 * cap ≤ a →
      lost ≤ cap →
        err ≤ a / 4 →
          extra ≤ 6 * a →
            raw + (8 * a - lost - err) = L →
              7 * a < 8 * a - lost - err ∧ 16 * a - cap - a / 4 ≤ 16 * a - lost - err ∧ raw + extra + a ≤ L
RhoFloor.Track98.budget_witness : have n := 4096;
have a := RhoFloor.Track98.budget n n;
have cap := (16 * a + n - 1) / n;
have L := RhoFloor.Track98.keyLength n a n;
2 * a + 3 ≤ 20 * a ∧
  4 * cap ≤ a ∧
    16 * a ≤ cap * n ∧
      4 * 100 + 4 ≤ n ∧
        RhoFloor.Track98.description n n + 2 * n * (32 + 1) + n + 2 ≤ 2 * a ∧ 32 * a ≤ 2 ^ 32 ∧ cap * (n / 2) ≤ L
@RhoFloor.Track98.chart_det : ∀ {K : Type} [inst : Field K] [CharP K 2] (u v : K),
  u ≠ 0 → v ≠ 0 → u ≠ v → u * v ^ 2 - v * u ^ 2 = u * v * (u + v) ∧ u * v * (u + v) ≠ 0
@RhoFloor.Track98.chart_pair : ∀ {K : Type} [inst : Field K] [CharP K 2] [Fintype K] (u v : K),
  u ≠ 0 →
    v ≠ 0 →
      u ≠ v → Function.Bijective fun c => (RhoFloor.Track98.quadratic c.1 c.2 u, RhoFloor.Track98.quadratic c.1 c.2 v)
@RhoFloor.Track98.kernel_rank : ∀ {K : Type} [inst : Field K] (a b : K),
  a ≠ 0 ∨ b ≠ 0 →
    ∀ (x y : K), x ≠ 0 → y ≠ 0 → RhoFloor.Track98.quadratic a b x = 0 → RhoFloor.Track98.quadratic a b y = 0 → x = y
@RhoFloor.Track98.repair_bijective : ∀ {m : ℕ}
  (L : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube m) (i j : Fin m),
  (∀ (x : RhoFloor.Track67.Cube m), L x = 0 → x i = 0 → x = 0) →
    Pi.single j 1 ∉ L.range → Function.Bijective ⇑(RhoFloor.Track98.repair L i j)
@RhoFloor.Track98.repair_radius : ∀ {m : ℕ} (L : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube m)
  (i j : Fin m) (u : RhoFloor.Track67.Cube m) {w : ℕ},
  1 ≤ w → RhoFloor.Track98.wt (L u) ≤ w - 1 → RhoFloor.Track98.wt ((RhoFloor.Track98.repair L i j) u) ≤ w
@RhoFloor.Track98.joint_syndrome : ∀ {m b t : ℕ} (G : Set (RhoFloor.Track67.Cube b))
  (A : RhoFloor.Track67.Cube b → Equiv.Perm (RhoFloor.Track67.Cube m))
  (f : RhoFloor.Track67.Cube m → RhoFloor.Track67.Cube b) (w : ℕ)
  (C : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube t)
  (D : RhoFloor.Track67.Cube b →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube t),
  (∀ (s : RhoFloor.Track67.Cube t), ∃ u y, RhoFloor.Track98.retained G A f w u y ∧ C u + D y = s) ↔
    ∀ (s : RhoFloor.Track67.Cube t),
      ∃ l ∈ G, ∃ z, RhoFloor.Track98.wt z ≤ w ∧ C ((Equiv.symm (A l)) z) + D (l + f ((Equiv.symm (A l)) z)) = s
@RhoFloor.Track98.chart_grade : ∀ {n r : ℕ},
  r + 2 ≤ n →
    ∀ (P : Equiv.Perm (RhoFloor.Track67.Cube n)),
      RhoFloor.Track67.Separated P (n - r - 2) (n - r - 2) → 3 * n - 2 * r - 4 ≤ RhoFloor.Track67.Tclean P
RhoFloor.Track98.chart_rate : ∃ ρ ∈ Set.Icc 0.2270921952 0.2270921953,
  Real.binEntropy ρ = (1 - ρ) * Real.log 2 ∧
    3 - 2 * ρ ∈ Set.Icc 2.5458156094 2.5458156096 ∧
      ∀ (N T w r b c h : ℝ),
        w ≤ ρ * N + c * h →
          b ≤ 8 * h → r = w + b * 65536 → 3 * N - 2 * r - 4 ≤ T → (3 - 2 * ρ) * N - 2 * (c + 524288) * h - 4 ≤ T
@RhoFloor.Track98.chart_miss : ∀ {I Ω : Type} [inst : Fintype I] [inst_1 : Fintype Ω] (law : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ law x) →
    ∀ (X : Ω → I → ℚ) (p : I → ℚ) (miss : Finset Ω),
      (∀ x ∈ miss, ∀ (i : I), X x i = 0) →
        (∀ (i j : I), ∑ x, law x * ((X x i - p i) * (X x j - p j)) ≤ if i = j then p i else 0) →
          0 < ∑ i, p i → ∑ x ∈ miss, law x ≤ 1 / ∑ i, p i
@RhoFloor.Track98.independent_charts : ∀ {q N : ℕ} {miss good bad : ℚ},
  1 / 4 ≤ good →
    miss ≤ 1 / 20 → 16 * N ^ 2 ≤ q → bad ≤ (1 - (good - miss)) ^ q → good - miss ≤ 1 → bad ≤ (1 / 2) ^ (5 * N ^ 2)
@RhoFloor.Track98.completion : ∀ {w r : ℕ} (E : RhoFloor.Track67.Cube w →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube r),
  Function.Surjective ⇑E →
    r ≤ w ∧
      ∃ free read,
        (∀ (x : RhoFloor.Track67.Cube w), read (E x) (free x) = x) ∧
          ∀ (y : RhoFloor.Track67.Cube r) (z : RhoFloor.Track67.Cube (w - r)), E (read y z) = y
@RhoFloor.Track98.distinct_pivots : ∀ {I J : Type} [Fintype I] (row : I → RhoFloor.Track67.Word J) (pivot : I → J),
  (∀ (i : I), row i (pivot i) = 1) →
    (∀ (i j : I), j ≠ i → row j (pivot i) = 0) → LinearIndependent RhoFloor.Track67.B row
@RhoFloor.Track98.gf_recovery : ∀ {m t : ℕ} (F : RhoFloor.Track67.Cube t → RhoFloor.Track67.Cube m)
  (G : RhoFloor.Track67.Cube m → RhoFloor.Track67.Cube t) (a : RhoFloor.Track67.Cube m) (r e : RhoFloor.Track67.Cube t),
  have u := a + F r + F (r + e);
  have v := r + e + G u;
  a + F r + u = F (r + e) ∧ r + e + v = G u
@RhoFloor.Track98.pivot_restore : ∀ {n : ℕ} (x c : RhoFloor.Track67.Cube n) (j : Fin n),
  c j = 1 → ∀ (bit : RhoFloor.Track67.B), ∑ i, c i * x i = bit → x j = bit - ∑ i ∈ Finset.univ.erase j, c i * x i
RhoFloor.Track98.orient : ∀ (f : ℕ → RhoFloor.Track67.B) (x y : ℕ),
  f x = 0 →
    f y = 1 →
      have u := min x y;
      have v := max x y;
      u < v ∧ (if f u = 0 then (u, v) else (v, u)) = (x, y)
@RhoFloor.Track98.extend_program : ∀ {n d s : ℕ} (emb : RhoFloor.Track67.Cube d → RhoFloor.Track67.Cube n)
  (back : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube d),
  Function.LeftInverse back emb →
    (∀ (i : Fin d), RhoFloor.Track67.coords back i ∈ RhoFloor.Track67.inputs n) →
      ∀ (g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube d)),
        RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs d) s g →
          ∃ f, RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs n) s f ∧ ∀ (x : RhoFloor.Track67.Cube d), f (emb x) = g x
@RhoFloor.Track98.all_swap : ∀ {n : ℕ},
  2 ≤ n →
    ∀ (P : Equiv.Perm (RhoFloor.Track67.Cube n)),
      Function.Involutive ⇑P →
        (∀ (x : RhoFloor.Track67.Cube n), P x ≠ x) → Equiv.Perm.sign P = 1 ∧ Function.Involutive ⇑P
@RhoFloor.Track98.history : ∀ {n s k : ℕ} (P : Equiv.Perm (RhoFloor.Track67.Cube n)),
  0 < n →
    RhoFloor.Track67.Separated P s k →
      n + s + k ≤ RhoFloor.Track67.Tclean P ∧
        ∀ (C : RhoFloor.Track67.CleanToffoliCircuit n), C.computes ⇑P → n + 1 + (n + s + k) ≤ RhoFloor.Track67.dim C.W
@RhoFloor.Track98.vector_cost : ∀ {n s k : ℕ} (P : Equiv.Perm (RhoFloor.Track67.Cube n)),
  0 < n → RhoFloor.Track67.Separated P s k → s + n ≤ RhoFloor.Track67.MC ⇑P
@RhoFloor.Track98.opposite_flats : ∀ {n s d : ℕ} (P : Equiv.Perm (RhoFloor.Track67.Cube n)),
  Function.Involutive ⇑P →
    d < n →
      ¬RhoFloor.Track67.Separated P s (n - 1 - d) →
        ∃ g,
          RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs n) s g ∧
            ∀ (c : RhoFloor.Track67.B), ∃ x K, d ≤ Module.finrank RhoFloor.Track67.B ↥K ∧ ∀ v ∈ K, g (P (x + v)) = c
@RhoFloor.Track98.local_mask : ∀ {n s d : ℕ} (P : Equiv.Perm (RhoFloor.Track67.Cube n)),
  RhoFloor.Track98.LocalHard P s d →
    ∀ (c : Fin n → RhoFloor.Track67.B),
      c ≠ 0 →
        ∀ (x : RhoFloor.Track67.Cube n) (K : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube n)),
          d ≤ Module.finrank RhoFloor.Track67.B ↥K →
            ∀ (g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
              RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs n) s g → ∃ v ∈ K, ∑ i, c i * P (x + v) i ≠ g (x + v)
@RhoFloor.Track98.price_bound : ∀ {n L a b : ℕ}, 0 < a → RhoFloor.Track98.Priced n a L b → b + a ≤ L
@RhoFloor.Track98.compression : ∀ {n s d L a : ℕ},
  0 < a →
    ∀ (family : RhoFloor.Track98.Bits L → Equiv.Perm (RhoFloor.Track67.Cube n)) (read : ℕ → RhoFloor.Track98.Bits L),
      RhoFloor.Track98.Replay family read a s d →
        ∀ (z : RhoFloor.Track98.Bits L),
          RhoFloor.Track98.Bad (family z) s d → ∃ w, ↑w < 2 ^ (L - a) ∧ RhoFloor.Track98.decoder read w = z
@RhoFloor.Track98.stretch_hole : ∀ {L : ℕ},
  0 < L → ∀ (C : RhoFloor.Track98.Bits (L - 1) → RhoFloor.Track98.Bits L), ∃ z, z ∉ Set.range C
@RhoFloor.Track98.exact_coverage : ∀ {n s d L a : ℕ},
  0 < n →
    0 < a →
      ∀ (family : RhoFloor.Track98.Bits L → Equiv.Perm (RhoFloor.Track67.Cube n)) (read : ℕ → RhoFloor.Track98.Bits L),
        RhoFloor.Track98.Replay family read a s d →
          ∀ z ∉ Set.range (RhoFloor.Track98.decoder read),
            s + 2 * n - 1 - d ≤ RhoFloor.Track67.Tclean (family z) ∧
              s + n ≤ RhoFloor.Track67.MC ⇑(family z) ∧ RhoFloor.Track98.LocalHard (family z) s d
RhoFloor.Track98.checked_log : ∀ (x : ℚ) (e k : ℕ) (lo hi : ℚ),
  RhoFloor.Track98.checkLog x e k lo hi → ↑lo ≤ Real.log ↑x + ↑e * Real.log 2 ∧ Real.log ↑x + ↑e * Real.log 2 ≤ ↑hi
RhoFloor.Track98.log_two_bounds : 0.69314718055 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.69314718057
RhoFloor.Track98.entropy_crossing : Real.binEntropy 0.2270921952 < (1 - 0.2270921952) * Real.log 2 ∧
  (1 - 0.2270921953) * Real.log 2 < Real.binEntropy 0.2270921953
RhoFloor.Track98.crossing_exists : ∃ r ∈ Set.Icc 0.2270921952 0.2270921953, Real.binEntropy r = (1 - r) * Real.log 2
RhoFloor.Track98.toy_free : Function.Involutive ⇑RhoFloor.Track98.toy ∧
  ∀ (x : RhoFloor.Track67.Cube 4), RhoFloor.Track98.toy x ≠ x
RhoFloor.Track98.toy_polar : ∀ (i : Fin 4),
  ∃ x y,
    RhoFloor.Track98.toy 0 + RhoFloor.Track98.toy x + RhoFloor.Track98.toy y + RhoFloor.Track98.toy (x + y) =
      Pi.single i 1
RhoFloor.Track98.toy_sep : RhoFloor.Track67.Separated RhoFloor.Track98.toy 0 0
RhoFloor.Track98.toy_local : RhoFloor.Track98.LocalHard RhoFloor.Track98.toy 0 4
RhoFloor.Track98.toy_replay : RhoFloor.Track98.Replay RhoFloor.Track98.toyKeys (fun x => 0) 1 0 4 ∧
  RhoFloor.Track98.Bad (RhoFloor.Track98.toyKeys 0) 0 4 ∧
    1 ∉ Set.range (RhoFloor.Track98.decoder fun x => 0) ∧
      Equiv.Perm.sign (RhoFloor.Track98.toyKeys 1) = 1 ∧ Function.Involutive ⇑(RhoFloor.Track98.toyKeys 1)
@RhoFloor.Track98.grouped_count : ∀ {U Y : Type} [inst : AddCommGroup Y] (Yset : U → Finset Y) (l : Y) (f : U → Y)
  (u : U), {y ∈ Yset u | f u = l + y}.card = if RhoFloor.Track98.groupHit Yset l f u then 1 else 0
@RhoFloor.Track98.grouped_mean : ∀ {U Y : Type} [inst : AddCommGroup Y] [inst_1 : Fintype Y] (Yset : U → Finset Y)
  (l : Y) (u : U),
  ↑{z | RhoFloor.Track98.groupHit Yset l (fun x => z) u}.card / ↑(Fintype.card Y) = ↑(Yset u).card / ↑(Fintype.card Y)
@RhoFloor.Track98.grouped_independence : ∀ {U Y Ω : Type} [inst : AddCommGroup Y] [inst_1 : Fintype Ω] (S : Finset U)
  (Yset : U → Finset Y) (l : Y) (f : Ω → U → Y) [Fintype Y] (r : ℕ),
  (∀ (g : ↥S → Y), {z | (fun u => f z ↑u) = g}.card = r) →
    {z | ∀ (u : ↥S), RhoFloor.Track98.groupHit Yset l (f z) ↑u}.card = r * ∏ u, (Yset ↑u).card
@RhoFloor.Track98.conditioned_loss : ∀ {U Y : Type} [inst : AddCommGroup Y] (Z : Finset U) (Yset : U → Finset Y) (l : Y)
  (f : U → Y), ∑ u ∈ Z, {y ∈ Yset u | f u = l + y}.card ≤ Z.card
@RhoFloor.Track98.conditioned_miss : ∀ {b m w : ℕ} (A : RhoFloor.Track67.Cube b → Equiv.Perm (RhoFloor.Track67.Cube m))
  (G : Set (RhoFloor.Track67.Cube b)),
  ∀ l ∉ G,
    ∀ (U : Set (RhoFloor.Track67.Cube m)) (f : RhoFloor.Track67.Cube m → RhoFloor.Track67.Cube b),
      (∀ u ∈ U, (∃ k, RhoFloor.Track98.wt ((A k) u) ≤ w) → f u = l) → ∀ u ∈ U, ¬RhoFloor.Track98.retained G A f w u 0
RhoFloor.Track98.wrong_plane : have xs := [1, 5, 17, 21];
have a := RhoFloor.Track98.columnWeight ![53, 57, 42, 46, 15, 21];
have b := RhoFloor.Track98.columnWeight ![53, 57, 42, 23, 37, 25];
1 ^^^ 5 ^^^ 17 = 21 ∧
  List.map RhoFloor.Track98.planeLabel xs = [1, 0, 0, 1] ∧
    List.filter (fun x => decide (a x ≤ 2)) xs = [21] ∧
      List.filter (fun x => decide (b x ≤ 2)) xs = [17] ∧
        List.filter (fun x => decide ((if RhoFloor.Track98.planeLabel x = 0 then a else b) x ≤ 2)) xs = []
@RhoFloor.Track98.edge_test : ∀ {n r k : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
  {X H : Finset (RhoFloor.Track67.Cube n)} (g : RhoFloor.Track67.Cube n → ℕ),
  (∀ x ∉ X, x ∉ H → F x = x) →
    (∀ x ∈ X,
        ∃ a ∈ RhoFloor.Track67.inputs n ^ r, a x = 1 ∧ (∀ y ∈ H, a y = 0) ∧ ∀ y ∈ X, y ≠ x → g y ≤ g x → a y = 0) →
      r + k + 1 < n →
        ∀ f ∈ RhoFloor.Track67.inputs n ^ (k + 1),
          (∀ a ∈ RhoFloor.Track67.inputs n ^ r, (RhoFloor.Track67.moment a) (f ∘ ⇑F) = 0) → ∀ x ∈ X, f (F x) = f x
@RhoFloor.Track98.global_chart : ∀ {n r : ℕ} (P : Equiv.Perm (RhoFloor.Track67.Cube n))
  (H X S : Finset (RhoFloor.Track67.Cube n)) (y₀ : RhoFloor.Track67.Cube n),
  (∀ x ∉ X, x ∉ H → P x = x) →
    ∀ (rank g : RhoFloor.Track67.Cube n → ℕ),
      (∀ x ∈ X \ S, P x = y₀ ∨ P x ∈ X \ S ∧ rank (P x) < rank x) →
        (∀ y ∈ H, y ≠ y₀ → ∃ x ∈ S, x ∈ X ∧ P x = y) →
          (∀ (x : RhoFloor.Track67.Cube n), RhoFloor.Track98.Hits H (n - r - 2) x) →
            (∀ x ∈ S, RhoFloor.Track98.Hits (X \ S) (n - r - 2) x) →
              (∀ x ∈ X,
                  ∃ t ∈ RhoFloor.Track67.inputs n ^ r,
                    t x = 1 ∧ (∀ y ∈ H, t y = 0) ∧ ∀ y ∈ X, y ≠ x → g y ≤ g x → t y = 0) →
                r + 2 ≤ n → 3 * n - 2 * r - 4 ≤ RhoFloor.Track67.Tclean P
@RhoFloor.Track98.log_grade : ∀ {N b : ℕ}, 2 ≤ N → b = Nat.clog 2 (64 * N ^ 2) → b * 65536 ≤ 524288 * Nat.clog 2 N
RhoFloor.Track98.label_slack : (63 + 4e-2 * 1024) * 2 / 1024 = 0.203046875 ∧
  0.203046875 < 0.21 ∧ 39e-3 * (2 + 31) = 1.287 ∧ 1.03 < 1.287 ∧ 64 * 1024 = 65536
@RhoFloor.Track98.block_count : ∀ {m : ℕ} (d : Fin m → ℚ) (p : ℚ),
  0 < p → (∀ (i : Fin m), d i ≤ p) → (63 + 4e-2 * ↑m) * p < ∑ i, d i → 64 ≤ {i | 4e-2 * p ≤ d i}.card
@RhoFloor.Track98.slot_mass : ∀ {S : Finset ℕ} {D : ℕ → ℕ},
  (∀ i ∈ S, 0 < D i) → ∑ z, RhoFloor.Track98.weight z = ↑S.card
@RhoFloor.Track98.isolation : ∀ {I J : Finset ℕ} {D : ℕ → ℕ},
  I.card = J.card →
    (∀ i ∈ I, 0 < D i) →
      (∀ j ∈ J, 0 < D j) →
        (∀ i ∈ I, ∀ j ∈ J, i < j → D j < D i) →
          ∀ (pay : RhoFloor.Track98.Slots D I ↪ RhoFloor.Track98.Slots D J),
            (∀ (z : RhoFloor.Track98.Slots D I), ↑z.fst ≤ ↑(pay z).fst) → J = I
@RhoFloor.Track98.moore_test : ∀ {K : Type} [inst : Field K] [CharP K 2] [inst_2 : Algebra RhoFloor.Track67.B K] {d : ℕ}
  (v : Fin d → K), (RhoFloor.Track98.mooreRows v).det ≠ 0 ↔ LinearIndependent RhoFloor.Track67.B v
@RhoFloor.Track98.moore_kernel : ∀ {K : Type} [inst : Field K] [CharP K 2] [inst_2 : Algebra RhoFloor.Track67.B K]
  {d : ℕ} (v : Fin d → K),
  LinearIndependent RhoFloor.Track67.B v →
    ∀ (x : K), (RhoFloor.Track98.mooreRows (Fin.cons x v)).det = 0 ↔ x ∈ Submodule.span RhoFloor.Track67.B (Set.range v)
@RhoFloor.Track98.balanced : ∀ {q : ℕ},
  0 < q → ∀ (bias : Fin q → ℚ) (δ p : ℚ), (∀ (i : Fin q), |bias i| ≤ δ) → ↑q * p = 1 + ∑ i, bias i → |p - 1 / ↑q| ≤ δ
@RhoFloor.Track98.affine_parity : ∀ {n : ℕ} {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)},
  f ∈ RhoFloor.Track67.inputs n → ∀ (x y : RhoFloor.Track67.Cube n), f 0 + f x + f y + f (x + y) = 0
@RhoFloor.Track98.cheap_flat : ∀ {n k : ℕ} (x : RhoFloor.Track67.Cube n)
  {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)},
  RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs n) k f →
    f ∈ RhoFloor.Track67.inputs n ^ (k + 1) ∧
      ∃ K, n ≤ Module.finrank RhoFloor.Track67.B ↥K + k + 1 ∧ ∀ v ∈ K, f (x + v) = f x
@RhoFloor.Track98.longest_hole : ∀ {X : Type} {u : ℕ} (C : X → X × Bool) (y : X × List Bool),
  y.2.length = u →
    y ∉ Set.range (RhoFloor.Track98.doubled C u) →
      ∀ (k : Fin (u + 1)) (x : X),
        RhoFloor.Track98.Valid C y (↑k) x →
          (∀ (j : Fin (u + 1)) (w : X), RhoFloor.Track98.Valid C y (↑j) w → j ≤ k) →
            ∃ b, List.drop (↑k) y.2 = b :: List.drop (↑k + 1) y.2 ∧ (x, b) ∉ Set.range C
@RhoFloor.Track98.order_wf : ∀ {X A : Type} [inst : LinearOrder A] [inst_1 : LinearOrder X] [WellFoundedLT A]
  [WellFoundedLT X] (u : ℕ), WellFounded fun x1 x2 => x1 < x2
@RhoFloor.Track98.primary_minimum : ∀ {X A : Type} {u : ℕ} [inst : LinearOrder A] [inst_1 : LinearOrder X] [Fintype A]
  [Fintype X] (C : X → X × Bool) (out : A → X × List Bool) (a₀ : A),
  (∀ (a : A), a₀ ≤ a) →
    (out a₀).2.length = u →
      out a₀ ∉ Set.range (RhoFloor.Track98.doubled C u) →
        ∃ k x b,
          RhoFloor.Track98.Valid C (out a₀) (↑k) x ∧
            (∀ (a : A) (j : Fin (u + 1)) (z : X),
                RhoFloor.Track98.Valid C (out a) (↑j) z →
                  RhoFloor.Track98.chain a₀ k x ≤ RhoFloor.Track98.chain a j z) ∧
              List.drop (↑k) (out a₀).2 = b :: List.drop (↑k + 1) (out a₀).2 ∧ (x, b) ∉ Set.range C
@RhoFloor.Track98.shared_minimum : ∀ {X A I : Type} [inst : LinearOrder A] (key : A → X) (eval : X → I → Bool) (a : A),
  (∀ (b : A), a ≤ b) →
    ∃ z, z = key a ∧ ∀ (i : I) (b : A), eval (key (min a b)) i = eval z i ∧ eval (key (min b a)) i = eval z i
@RhoFloor.Track98.placement : ∀ {A I : Type} [inst : LinearOrder A] (avoid OMIN OL₂ S₂ ZPPNP : (I → Bool) → Prop),
  (∀ (f : I → Bool), avoid f → S₂ f) →
    OMIN = OL₂ →
      (∀ (f : I → Bool), OL₂ f → S₂ f) →
        (∀ (f : I → Bool), S₂ f → ZPPNP f) →
          ∀ (bit : A → I → Bool) (a : A),
            (∀ (b : A), a ≤ b) →
              (∀ (b : A), (∀ (c : A), b ≤ c) → OMIN (bit b)) →
                ∀ (other : I → Bool),
                  avoid other →
                    OMIN (bit a) ∧
                      OL₂ (bit a) ∧
                        S₂ (bit a) ∧
                          ZPPNP (bit a) ∧
                            ZPPNP other ∧ ∀ (i : I) (b : A), bit (min a b) i = bit a i ∧ bit (min b a) i = bit a i
RhoFloor.Track98.constant_generator : have C := fun x => (false, false);
have y := (false, [false, true]);
y ∉ Set.range (RhoFloor.Track98.doubled C 2) ∧ RhoFloor.Track98.Valid C y 1 true ∧ (true, true) ∉ Set.range C
@RhoFloor.Track98.canonical : ∀ {L n s d a : ℕ} {A : Type} [inst : LinearOrder A],
  2 ≤ n →
    0 < a →
      ∀ (family : RhoFloor.Track98.Bits L → Equiv.Perm (RhoFloor.Track67.Cube n)) (read : ℕ → RhoFloor.Track98.Bits L),
        RhoFloor.Track98.Replay family read a s d →
          (∀ (k : RhoFloor.Track98.Bits L) (x : RhoFloor.Track67.Cube n), (family k) x ≠ x) →
            (∀ (k : RhoFloor.Track98.Bits L), Function.Involutive ⇑(family k)) →
              ∀ (key : A → RhoFloor.Track98.Bits L) (m : A),
                (∀ (y : A), m ≤ y) →
                  key m ∉ Set.range (RhoFloor.Track98.decoder read) →
                    ∃ z,
                      z = key m ∧
                        Equiv.Perm.sign (family z) = 1 ∧
                          Function.Involutive ⇑(family z) ∧
                            s + 2 * n - 1 - d ≤ RhoFloor.Track67.Tclean (family z) ∧
                              s + n ≤ RhoFloor.Track67.MC ⇑(family z) ∧
                                RhoFloor.Track98.LocalHard (family z) s d ∧
                                  ∀ (x : RhoFloor.Track67.Cube n) (y : A),
                                    (family (key (min m y))) x = (family z) x ∧
                                      (Equiv.symm (family (key (min y m)))) x = (family z) x
RhoFloor.Track98.toy_canonical : (∀ (z : RhoFloor.Track98.Bits 8) (x : RhoFloor.Track67.Cube 4),
    (RhoFloor.Track98.toyKeys z) x ≠ x) ∧
  (∀ (z : RhoFloor.Track98.Bits 8), Function.Involutive ⇑(RhoFloor.Track98.toyKeys z)) ∧
    3 ≤ RhoFloor.Track67.Tclean (RhoFloor.Track98.toyKeys 1) ∧
      4 ≤ RhoFloor.Track67.MC ⇑(RhoFloor.Track98.toyKeys 1) ∧
        RhoFloor.Track98.LocalHard (RhoFloor.Track98.toyKeys 1) 0 4
RhoFloor.Track98.toy_zero_local : ¬RhoFloor.Track98.LocalHard (RhoFloor.Track98.toyKeys 0) 0 4
RhoFloor.Track98.reduction_model : have C := fun x x_1 => (false, false);
have pack := fun p => if p = (false, false) then 0 else 1;
have table := fun z x => decide (z ≠ 0);
have cost := fun T => if T [false, false, false, false] = true then 1 else 0;
have query := fun p => if p = (false, false) then some false else none;
(∀ (z : Bool × Bool), pack z ∈ Set.range (RhoFloor.Track98.decoder fun x => 0) → z ∈ Set.range (C ())) ∧
  RhoFloor.Track98.Oracle (C ()) query ∧
    (∀ (z : RhoFloor.Track98.Bits 8),
        RhoFloor.Track98.LocalHard (RhoFloor.Track98.toyKeys z) 0 4 → 0 < cost (table z)) ∧
      (∀ (z : RhoFloor.Track98.Bits 8) (x : Bool),
          (∀ (p : List Bool), p.length = 4 → RhoFloor.Track98.path (C ()) x p = table z p) → cost (table z) ≤ 0) ∧
        ((∃ f, True ∧ ∀ (i : Unit), f i ∉ Set.range (C i)) ↔
          ∃ g, True ∧ ∀ (i : Unit), ¬RhoFloor.Track98.Bad (RhoFloor.Track98.toyKeys (g i)) 0 4)
@RhoFloor.Track98.conjunction : ∀ {X I : Type} (S : RhoFloor.Track67.Space X) (a : I → RhoFloor.Track67.Word X),
  (∀ (i : I), a i ∈ S) → ∀ (s : Finset I), s.Nonempty → RhoFloor.Track67.Cheap S (s.card - 1) (∏ i ∈ s, a i)
@RhoFloor.Track98.transported : ∀ {n m : ℕ},
  m < n →
    ∀ (P : Equiv.Perm (RhoFloor.Track67.Cube n)) (a b : Fin (n - m) → RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
      (∀ (i : Fin (n - m)), a i ∈ RhoFloor.Track67.inputs n) →
        (∀ (i : Fin (n - m)), b i ∈ RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑P)) →
          (∀ (x : RhoFloor.Track67.Cube n), (∀ (i : Fin (n - m)), a i x = 1) ↔ ∀ (i : Fin (n - m)), b i x = 1) →
            (∃ x, ∀ (i : Fin (n - m)), a i x = 1) →
              (∃ y i, a i y = 0) → n - m - 1 + 1 = n - m ∧ ¬RhoFloor.Track67.Separated P (n - m - 1) (n - m - 1)
@RhoFloor.Track98.scaling : ∀ {n m c : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track67.B K]
  [FiniteDimensional RhoFloor.Track67.B K],
  Module.finrank RhoFloor.Track67.B K = n →
    c * m < n →
      ∀ (β : Fin m → K) (H : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube c),
        ∃ a, a ≠ 0 ∧ ∀ z ∈ Submodule.span RhoFloor.Track67.B (Set.range β), H (a * z) = 0
@RhoFloor.Track98.power_line : ∀ {K : Type} [inst : Field K] (e : ℕ) (a z : K) (S : Subfield K),
  z ∈ S → (a * z) ^ e ∈ (fun t => a ^ e * t) '' ↑S
@RhoFloor.Track98.guarded : ∀ {X : Type} (P D : Equiv.Perm X) (V : Set X),
  (∀ x ∈ V, D x = x) →
    Function.Involutive ⇑D →
      Function.Involutive ⇑(Equiv.trans P (Equiv.trans D (Equiv.symm P))) ∧
        ∀ (x : X), P x ∈ V → (Equiv.trans P (Equiv.trans D (Equiv.symm P))) x = x
@RhoFloor.Track98.compose_invariant : ∀ {X : Type} (P Q : Equiv.Perm X) (V : Set X),
  (∀ (x : X), P x ∈ V ↔ x ∈ V) → (∀ (x : X), Q x ∈ V ↔ x ∈ V) → ∀ (x : X), Q (P x) ∈ V ↔ x ∈ V
RhoFloor.Track98.triple_guard : ∀ (m : ℕ), 0 < m → 2 * m < 3 * m ∧ m < 3 * m ∧ 3 * m - m - 1 = 2 * m - 1
@RhoFloor.Track98.gold_apn : ∀ {K : Type} [inst : Field K] [CharP K 2] (a x y : K),
  a ≠ 0 → ((x + a) ^ 3 + x ^ 3 = (y + a) ^ 3 + y ^ 3 ↔ x = y ∨ x = y + a)
@RhoFloor.Track98.inversion_odd : ∀ {n : ℕ} {K : Type} [inst : Field K] [CharP K 2] [inst_2 : Fintype K]
  [inst_3 : DecidableEq K], 2 ≤ n → Fintype.card K = 2 ^ n → Equiv.Perm.sign (Equiv.inv K) = -1
@RhoFloor.Track98.ascend_correct : ∀ {X : Type} (D : X → X × X) (pre : X × X → Option X),
  RhoFloor.Track98.Oracle D pre →
    ∀ (d : ℕ) (T : List Bool → X),
      (∀ (x : X),
          RhoFloor.Track98.ascend pre d T = Sum.inl x →
            ∀ (p : List Bool), p.length = d → RhoFloor.Track98.path D x p = T p) ∧
        ∀ (p : X × X), RhoFloor.Track98.ascend pre d T = Sum.inr p → p ∉ Set.range D
@RhoFloor.Track98.tree_contradiction : ∀ {X : Type} (D : X → X × X) (pre : X × X → Option X),
  RhoFloor.Track98.Oracle D pre →
    ∀ (d s : ℕ) (T : List Bool → X) (cost : (List Bool → X) → ℕ),
      s < cost T →
        (∀ (x : X), (∀ (p : List Bool), p.length = d → RhoFloor.Track98.path D x p = T p) → cost T ≤ s) →
          ∃ p, RhoFloor.Track98.ascend pre d T = Sum.inr p ∧ p ∉ Set.range D
@RhoFloor.Track98.fourth_power : ∀ {M a c d : ℕ},
  0 < M → 1 ≤ a → 2 * c < M → d ≤ c * Nat.log 2 M → d * (M ^ 2 + M) < (M ^ 4) ^ a ∧ (M ^ 4) ^ a = M ^ (4 * a)
@RhoFloor.Track98.padding_rate : ∀ {m a : ℕ},
  0 < a →
    3 * a ≤ m →
      have N := 2 ^ (m / (3 * a));
      2 ^ (m / 3 - a) ≤ N ^ a ∧
        N ^ a ≤ 2 ^ (m / 3) ∧ Nat.clog 2 (32 * RhoFloor.Track98.budget N (N ^ a)) ≤ 2 * (m / 3) + 9
@RhoFloor.Track98.selector_E : ∀ {a m d : ℕ},
  0 < a →
    3 * a ≤ m →
      d ≤ m →
        ∀ (selectorP restricted paddedE : Prop),
          (selectorP → restricted) →
            (restricted → d ≤ m → paddedE) →
              ∀ (cost localCost : ℕ),
                (2 ^ (m / (3 * a))) ^ a < localCost → localCost ≤ cost → selectorP → paddedE ∧ 2 ^ (m / 3 - a) < cost
RhoFloor.Track98.selector_E_witness : have a := 1;
have m := 36;
have N := 2 ^ (m / (3 * a));
have d := Nat.clog 2 (32 * RhoFloor.Track98.budget N (N ^ a));
N = 4096 ∧ d = 32 ∧ d ≤ m ∧ (∃ f, ∀ (i : Fin d), ↑(f i) = ↑i) ∧ 2 ^ (m / 3 - a) < 4097
@RhoFloor.Track98.selector_equivalence : ∀ {X I : Type} {L n s d a : ℕ},
  0 < a →
    ∀ (C : I → X → X × Bool) (D : I → X → X × X) (pre : I → X × X → Option X) (back : I → X × X → X × Bool)
      (family : I → RhoFloor.Track98.Bits L → Equiv.Perm (RhoFloor.Track67.Cube n))
      (read : I → ℕ → RhoFloor.Track98.Bits L) (enc : I → I) (pack : X × Bool → RhoFloor.Track98.Bits L)
      (table : I → RhoFloor.Track98.Bits L → List Bool → X) (cost : I → (List Bool → X) → ℕ)
      (fpA : (I → X × Bool) → Prop) (fpS : (I → RhoFloor.Track98.Bits L) → Prop),
      (∀ (i : I), RhoFloor.Track98.Replay (family i) (read i) a s d) →
        (∀ (i : I) (z : X × Bool), pack z ∈ Set.range (RhoFloor.Track98.decoder (read i)) → z ∈ Set.range (C (enc i))) →
          (∀ (i : I), RhoFloor.Track98.Oracle (D i) (pre i)) →
            (∀ (i : I), ∀ p ∉ Set.range (D i), back i p ∉ Set.range (C i)) →
              (∀ (i : I) (z : RhoFloor.Track98.Bits L),
                  RhoFloor.Track98.LocalHard (family i z) s d → s < cost i (table i z)) →
                (∀ (i : I) (z : RhoFloor.Track98.Bits L) (x : X),
                    (∀ (p : List Bool), p.length = d → RhoFloor.Track98.path (D i) x p = table i z p) →
                      cost i (table i z) ≤ s) →
                  (∀ (f : I → X × Bool), fpA f → fpS fun i => pack (f (enc i))) →
                    (∀ (g : I → RhoFloor.Track98.Bits L),
                        fpS g → fpA fun i => RhoFloor.Track98.treeOutput (pre i) d (back i) (table i (g i))) →
                      ((∃ f, fpA f ∧ ∀ (i : I), f i ∉ Set.range (C i)) ↔
                        ∃ g, fpS g ∧ ∀ (i : I), ¬RhoFloor.Track98.Bad (family i (g i)) s d)
@RhoFloor.Track98.rr_window : ∀ {a c ε : ℝ}, 0 < c → 0 < ε → ((∃ α, 1 < α * ε ∧ 1 + α * c < a) ↔ 1 + c / ε < a)
@RhoFloor.Track98.support_density : ∀ {L N gap : ℕ} (keys : RhoFloor.Track98.Bits L → RhoFloor.Track98.Bits (2 ^ N)),
  L + gap ≤ 2 ^ N → (Finset.image keys Finset.univ).card * 2 ^ gap ≤ Fintype.card (RhoFloor.Track98.Bits (2 ^ N))
```
