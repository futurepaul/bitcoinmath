# Lean 4 Upgrade Blueprint — Formalizing Track 1 Phase 1 & Phase 2 (`RhoFloor/LangSheafFixedGenFloor.lean`)

**Goal:** Drop-in, 0-`sorry`, 0-custom-`axiom` Lean 4 module replacing the five genus-$25$/genus-$4$ hypotheses of [FixedGenWeilTransferFloor.lean:8016](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/FixedGenWeilTransferFloor.lean#L8016) with our single Astra-approved genus-$4$ Lang-sheaf bound (`14√p`) and genus-$37$ 4-shift bound (`104√p`), upgrading:
- **`secp256k1` (`256b`, single fixed $G$):**
  - $g_{\min}$ (`xOnlyLsb`): `signRank` `1,608 → 23,903,366`, `MAJ W` `116 → 1,450,805`, `THR_s` `7 → 15`, PLUS new single-key `3-NOF ≥ 4`, `MAJ ∘ Poly₂ ≥ 11`, `MAJ ∘ IntPTF₂(W=N²) ≥ 2`!
  - $g_{\mathrm{ev}}$ (`yEvenLsb`, BIP-340): `signRank` `633 → 2,145,761`, `MAJ W` `45 → 148,995`, `THR_s` `6 → 13`, PLUS new single-key `3-NOF ≥ 2`, `MAJ ∘ Poly₂ ≥ 4`!
- **`NIST P-384` (`384b`):** `signRank ≥ 1.171 × 10¹²` / `8.522 × 10¹⁰`, `THR_s ≥ 23` / `21`, `MAJ ∘ Poly₂ ≥ 83` / `30`!
- **`NIST P-521` (`521b`):** `signRank ≥ 1.312 × 10¹⁷` / `8.259 × 10¹⁵`, **`THR_s ≥ 31`** / `29`, `MAJ ∘ Poly₂ ≥ 844` / `278`!

*(No existing `.lean` files are modified; this is a strictly additive new module importing existing 0-`sorry` machinery.)*

---

## 1. What Is Already 0-`sorry` in `rhofloor` (Reused Directly!)

| Existing File & Declaration | Line | Role in Upgraded Module |
|---|---:|---|
| `FixedGenWeilTransferFloor.PrimeWeierstrassFixedGen` | `5260` | Exact curve + single fixed generator structure (`isValidX`, `kHalf`, `kEven`, `xOnlyLsb`, `yEvenLsb`, `yEvenSign`) |
| `FixedGenWeilTransferFloor.weierstrass_chi_shift_ap_sum_abs_le` | `5075` | Exact validity-mask Gram off-diagonal `≤ 6√p P^*(p, Y)` |
| `BezoutSchatten4LsbFloor.partial_to_total_forster_signRank_lb` | `2586` | Partial-to-total Forster `signRank ≥ √(XY) / (2‖M_V‖ + ‖M_χ‖)` |
| `MurogaThrThrFloor.partial_thrOfLTF_weightSum_lower_trig_right` | `1977` | Exact bias-aware `|V| ≤ (W-1)|bias| + W · stairConst(Y) · B · √(XY)` |
| `SingleKeyForsterTC0Floor.stairConst_two_pow_le` | `1180` | Exact `stairConst(2^b) ≤ (4/π)(1 + ((b-1)/2) ln 2) + π/14` |
| `MurogaThrThrFloor.murogaWeightBound` | `333` | Exact `s · ⌊√((s+1)^(s+1)) / 2^s⌋` (`M(12), M(14), M(30)` certs) |
| `SecpU3Ptf2Floor.total_extension_u3_circuit_floors` | `7644` | All 6 Phase 2 `U³` bounds (`3-NOF`, `IntPTF₂`, `MAJ ∘ IntPTF₂`, `MAJ ∘ RealPTF₂`, `MAJ ∘ Poly₂`, `SYM ∘ AND₂`) |
| `SecpU3Ptf2Floor.split3_shifts_distinct` | `8175` | Pairwise distinctness of all 4 shifts in 3-way mixed-radix bit-split |

---

## 2. Minimal Curve-Hypothesis Interfaces (Zero Custom `axiom`s!)

Replaces the **five** old hypotheses (`hWeil_cos`, `hWeil_ey`, `hWeil_rs`, `hWeil_rm` on genus-$25$ `X̃_S` + `hCc` on genus-$4$ `C_c`) with three tiny, transparent 1D Lang-sheaf hypotheses passed explicitly to the theorems:

```lean
/-- Phase 1 main hypothesis: genus-4 Lang-sheaf + Artin–Schreier GOS bound on H = C̃_c
(Phase 1 PROOF_DRAFT.md Theorem 2.1(1); valid for all odd-prime-order curves, p ≥ 5). -/
def HasLangSheafGenus4Bound {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) : Prop :=
  ∀ (c : ZMod p), c ≠ 0 → ∀ (α β : ZMod n) (ξ η₁ η₂ : ZMod p),
    (α ≠ 0 ∨ β ≠ 0 ∨ ξ ≠ 0 ∨ η₁ ≠ 0 ∨ η₂ ≠ 0) →
    ‖∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c then
          (ZMod.stdAddChar (ξ * E.ptX k₁ + η₁ * E.ptY k₁ + η₂ * E.ptY k₂) : ℂ) *
          (ZMod.stdAddChar (α * (k₁ : ZMod n) + β * (k₂ : ZMod n)) : ℂ)
        else 0‖ ≤
      if η₁ ≠ 0 ∨ η₂ ≠ 0 then 14 * Real.sqrt (p : ℝ)
      else if ξ ≠ 0 then 12 * Real.sqrt (p : ℝ)
      else 6 * Real.sqrt (p : ℝ) + 2

/-- Phase 1 & 2 bias hypothesis: genus-1 Lang-sheaf + Artin–Schreier GOS bound on E \ {O}
(Phase 1 PROOF_DRAFT.md Theorem 2.1(2)). -/
def HasLangSheafEllipticBound {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) : Prop :=
  ∀ (α : ZMod n) (ξ η : ZMod p), (ξ ≠ 0 ∨ η ≠ 0) →
    ‖∑ k ∈ Finset.Icc 1 (n - 1),
        (ZMod.stdAddChar (ξ * E.ptX k + η * E.ptY k) : ℂ) *
        (ZMod.stdAddChar (α * (k : ZMod n)) : ℂ)‖ ≤
      (if η ≠ 0 then 4 else 3) * Real.sqrt (p : ℝ)

/-- Phase 2 hypothesis: genus-37 Lang-sheaf + Artin–Schreier GOS bound on 4-shift curve H_S
(Phase 2 PHASE2_PROOF_DRAFT.md Theorem 1, m = 4). -/
def HasLangSheaf4ShiftBound {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (E : PrimeWeierstrassFixedGen p n) : Prop :=
  ∀ (s₁ s₂ s₃ s₄ : ZMod p),
    s₁ ≠ s₂ → s₁ ≠ s₃ → s₁ ≠ s₄ → s₂ ≠ s₃ → s₂ ≠ s₄ → s₃ ≠ s₄ →
    ∀ (α₁ α₂ α₃ α₄ : ZMod n) (ξ η₁ η₂ η₃ η₄ : ZMod p),
      (α₁ ≠ 0 ∨ α₂ ≠ 0 ∨ α₃ ≠ 0 ∨ α₄ ≠ 0 ∨ ξ ≠ 0 ∨ η₁ ≠ 0 ∨ η₂ ≠ 0 ∨ η₃ ≠ 0 ∨ η₄ ≠ 0) →
      ‖∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        ∑ k₃ ∈ Finset.Icc 1 (n - 1), ∑ k₄ ∈ Finset.Icc 1 (n - 1),
          if E.ptX k₂ - E.ptX k₁ = s₂ - s₁ ∧
             E.ptX k₃ - E.ptX k₁ = s₃ - s₁ ∧
             E.ptX k₄ - E.ptX k₁ = s₄ - s₁ then
            (ZMod.stdAddChar (ξ * (E.ptX k₁ - s₁) + η₁ * E.ptY k₁ + η₂ * E.ptY k₂ +
              η₃ * E.ptY k₃ + η₄ * E.ptY k₄) : ℂ) *
            (ZMod.stdAddChar (α₁ * (k₁ : ZMod n) + α₂ * (k₂ : ZMod n) +
              α₃ * (k₃ : ZMod n) + α₄ * (k₄ : ZMod n)) : ℂ)
          else 0‖ ≤
        if η₁ ≠ 0 ∨ η₂ ≠ 0 ∨ η₃ ≠ 0 ∨ η₄ ≠ 0 then 104 * Real.sqrt (p : ℝ)
        else if ξ ≠ 0 then 96 * Real.sqrt (p : ℝ)
        else 72 * Real.sqrt (p : ℝ) + 8
```

---

## 3. Exact 5-Section Structure of `RhoFloor/LangSheafFixedGenFloor.lean` (~700–900 Lines Total!)

1. **Section 1 — Elementary Fourier $\ell^1$ & Frequency-Split Lemmas (~250 lines):**
   - `oddParity_fourier_coeff_eq` & `oddParity_fourier_L1_le`: exact $c_\alpha(m) = \frac{i}{m}\tan(\pi\alpha/m)$ ($c_0 = 0$) and $\sum_\alpha |c_\alpha(m)| \le \frac{2}{\pi}\ln m + \frac{4}{\pi}(1 - \frac{\ln 2}{2})$ (pure `Real.tan`/`Real.cot` + `Finset` Jensen integral).
   - `minRepParity_fourier_coeff_eq` & `minRepParity_fourier_L1_le`: exact $d_\alpha(n) = \frac{(-1)^{M+\alpha}\sec(\pi\alpha/n) - 1}{n}$ and $\sum_\alpha |d_\alpha(n)| \le \frac{2}{\pi}\ln n + \frac{4}{\pi}(1 - \frac{\ln 2}{2}) + \frac{1}{2}$ (via `csc x = cot x + tan(x/2)`).
   - `indicatorFourierSum_freqSplit_le`: Astra's 3-line split at $R = Z/4$ giving $\frac{1}{p}\sum_{\xi \neq 0} \|\widehat{\mathbf{1}_I}(\xi)\| \le 1 + \frac{2}{\pi}\ln(2p/Z)$ for $|I| = 2^N / Z$ ($4 \le Z \le 2^{N-1}$).
2. **Section 2 — Zero-Ramp Parity Lift Identities & Shifted Correlation Bounds (~180 lines):**
   - `xOnlyLsb_fourLift_eq` and `yEvenLsb_fourLift_eq` (zero-ramp exact identity using `w(0)=0, w(y)=(-1)^y`).
   - `complete_minRep_corr_le`, `complete_yEven_corr_le`, `incomplete_minRep_corr_le`, `incomplete_yEven_corr_le`, `singleInterval_bias_minRep_le`, `singleInterval_bias_yEven_le` (literally matching Phase 1 Theorem 1!).
3. **Section 3 — Sharp-Diagonal Gershgorin Transfer & Generic Phase 1 Theorem (~150 lines):**
   - Tighten `curvePairMat_hasOpNormLe` diagonal from `2^a` to `2^a / 2 + (3/2)√p P^*(p, Y)` using `validIndicator_eq_half_one_add_chi` + `HasLangSheafEllipticBound` ($\alpha = 0, \eta = 0$).
   - Wire directly into `partial_to_total_forster_signRank_lb`, `partial_thrOfLTF_weightSum_lower_trig_right`, `stairConst_two_pow_le`, and `murogaWeightBound`.
4. **Section 4 — Phase 2 `U³` Single-Fixed-$G$ Box-Norm Theorem (~120 lines):**
   - `singleGen_box3Norm_le_of_langSheaf4Shift`: applies `split3_shifts_distinct` + `HasLangSheaf4ShiftBound` + `indicatorFourierSum_freqSplit_le` ($Z = Y^2$) directly into `SecpU3Ptf2Floor.total_extension_u3_circuit_floors`!
5. **Section 5 — Concrete Certified `secp256k1`, `NIST P-384`, & `NIST P-521` Flagship Corollaries (~150 lines):**
   - Drop-in `norm_num` / rational-enclosure certificates exported straight from `exp7` & `exp8` (note: `murogaWeightBound 30 = 3650292274057740` certifies `31 ≤ s` on `NIST P-521` in one `decide` / `norm_num` call!).

**Estimated Lean Formalization Effort:** ~1–2 focused sessions (~800 lines, 0-`sorry`, zero changes to any existing Lean file, instant `14,865×` `secp256k1` sign-rank upgrade + first-ever single-fixed-$G$ `U³` `PTF₂` Lean theorems!).
