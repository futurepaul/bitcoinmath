# Track 18 Lean 4 Status & Axiom Audit

**Module:** [`RhoFloor/Frontier/Track18.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean) (10,453 lines; note: for any future standalone Palomar registry export, split at the Section 2 / Section 3 boundary around L4429 to stay under Palomar's 10,000-line/file limit)  
**Imports:** `Mathlib`, `RhoFloor.Secp256k1`, and `RhoFloor.WeilCharSumEngine` ONLY (no `FixedGenWeilTransferFloor`, no `Track11`, no `Track16`, no `.olean` rebuilds).  
**Context:** Elementary Lean 4 formalization of the classical Weil–Bombieri additive exponential-sum upper bounds (`D = 2g - 1 + m_∞ ∈ {3, 4}`; cf. Bombieri's theorem and Cochrane–Pinner eq. (1.3); note the base-field `x`-only bound was also formalized earlier in [`Track11.lean#L1162`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L1162)). Formalizes degree upper bounds (`≤ 4`, `≤ 3`) and root modulus bounds (`≤ √p`); exact degree and purity are not separately formalized.  
**Hygiene:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe`, `0` warnings, `0` errors.  
**Verification Commands (both passed, exit code `0`, ~22 s):**
- `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track18.lean`
- `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean --stdin < RhoFloor/Frontier/Track18.lean`

---

## 1. Headline Theorems & Exact Locations

| Section | Theorem / Definition | Exact Link | Summary of Proved Result |
| :--- | :--- | :--- | :--- |
| Section 1 | `bombieri_stepanov_langSheaf_master_assembly` | [`Track18.lean#L1425`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L1425) | Cesàro power-sum descent: Fence 1 (`R.card ≤ D`) + Fence 2 twists ⇒ `∀ ω ∈ R, ‖ω‖ ≤ √p`, `∀ m ≥ 1, ‖S m‖ ≤ D (√p)^m`, and `‖S 1‖ ≤ D √p`. |
| Section 2 | `ArtinSchreierEllipticRing.artinSchreier_elliptic_affine_le` | [`Track18.lean#L3733`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L3733) | Unified Bombieri–Stepanov upper bound on Artin–Schreier covers $t^p - t = \xi x + \eta y + c$ for **both** $\eta \ne 0$ ($m_\infty = 3, g = 2p - 1$) and $\eta = 0, \xi \ne 0$ ($m_\infty = 2, g = (3p - 1)/2$). |
| Section 2 | `twistedEllipticCharSum_bombieri_even_bound` | [`Track18.lean#L4271`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L4271) | Unconditional even-degree bound `‖S_{2k}(ξ, η)‖ ≤ (4p + 2) p^k` for all `(ξ, η) ≠ (0, 0)`, all $p \ge 5$, all $k \ge 3$ (including $p \mid 2k$). |
| Section 2 | `twistedEllipticSumSeq_fence2_twists` | [`Track18.lean#L4353`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L4353) | Complete unconditional Fence 2 discharge for ALL `(ξ, η) ≠ (0, 0)` and all $k \ge 3$. |
| Section 3 | `linearMap_trace_exact_seq` | [`Track18.lean#L4445`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L4445) | Short-exact-sequence trace additivity over any field $K$. |
| Section 3 | `EllipticCoordRing.quotTrace_mul` | [`Track18.lean#L5188`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L5188) | Principal-product trace additivity `quotTrace (f₁ * f₂) g = quotTrace f₁ g + quotTrace f₂ g`. |
| Section 3 | `EllipticCoordRing.quotTrace_X` | [`Track18.lean#L5274`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L5274) | Universal $a,b$-free formula `quotTrace f e₂ = -2 c_{D-2} + c_{D-1}²` for all monic $f$ of degree $D \ge 2$. |
| Section 3 | `EllipticCoordRing.quotTrace_Y` | [`Track18.lean#L5411`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L5411) | Universal $a,b$-free formula `quotTrace f e₃ = (if D = 2 then 0 else -3 c_{D-3}) + 3 c_{D-2} c_{D-1} - c_{D-1}³` for all monic $f$ of degree $D \ge 2$. |
| Section 4B | `AffPt.divIdeal_injective` | [`Track18.lean#L5997`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L5997) | Unique factorization of effective affine divisor ideals $I(D) = \prod_{P \in D} \mathfrak{m}_P$. |
| Section 4B | `AffPt.exists_monic_of_divSum_eq_zero` | [`Track18.lean#L6137`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L6137) | Monic generator construction + exact point-sum trace equivalence `quotTrace f e₂ = ∑ P.x`, `quotTrace f e₃ = ∑ P.y`. |
| Section 4B | `AffPt.exists_divIdeal_eq_span` | [`Track18.lean#L6533`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L6533) | Elementary surjective principal-ideal factorization over algebraically closed $L$ ($\mathrm{char} \ne 2$, $\Delta \ne 0$). |
| Section 4C | `divEquivParam` | [`Track18.lean#L8175`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L8175) | Exact bijection `FrobInvDiv a b d ≃ MonicDeg a b d ⊕ Σ Q, MonicDegVanish a b (d+1) Q.neg` for all $d \ge 1$. |
| Section 4C | `divCharSum_eq_zero_of_eta_ne_zero` | [`Track18.lean#L8364`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L8364) | Exact vanishing $c_d = 0$ for all $d \ge 5$ whenever $\eta \ne 0$ ($p \ge 5$, smooth $E$). |
| Section 4C | `divCharSum_eq_zero_of_eta_eq_zero` | [`Track18.lean#L8475`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L8475) | Exact vanishing $c_d = 0$ for all $d \ge 4$ whenever $\eta = 0, \xi \ne 0$ ($p \ge 5$, smooth $E$). |
| Section 5A | `twistedEllipticSumSeq_eq_fixPt_sum` | [`Track18.lean#L8819`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L8819) | Identification of $S_m(\xi, \eta)$ with Frobenius-fixed point orbit-trace sum over `FixPt a b m`. |
| Section 5B | `divCharSum_newton_rec` | [`Track18.lean#L9738`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L9738) | Purely finite `PowerSeries ℂ` proof of Newton's identities $d c_d = \sum_{k=1}^d S_k c_{d-k}$ ($\forall d \ge 1$). |
| Section 5C | `exists_roots_of_newton_rec` | [`Track18.lean#L9870`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L9870) | Algebraic root extraction from Newton's identities + finite support. |
| Section 5C | `exists_Lpoly_roots_of_eta_ne_zero` | [`Track18.lean#L10041`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L10041) | Complete Fence 1 discharge for $\eta \ne 0$: $\exists R, |R| \le 4 \wedge \forall m \ge 1, S_m(\xi, \eta) = -\sum_{\omega \in R} \omega^m$. |
| Section 5C | `exists_Lpoly_roots_of_eta_eq_zero` | [`Track18.lean#L10057`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L10057) | Complete Fence 1 discharge for $\eta = 0, \xi \ne 0$: $\exists R, |R| \le 3 \wedge \forall m \ge 1, S_m(\xi, 0) = -\sum_{\omega \in R} \omega^m$. |
| Section 6 | `elliptic_expSum_sharp_weil_eta_ne_zero` | [`Track18.lean#L10090`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L10090) | **100% UNCONDITIONAL** sharp Weil bound: $\forall m \ge 1, \|S_m(\xi, \eta)\| \le 4 p^{m/2}$ and $\|S_1(\xi, \eta)\| \le 4\sqrt{p}$ ($\eta \ne 0$, all smooth $E/\mathbb{F}_p$, $p \ge 5$). |
| Section 6 | `elliptic_expSum_sharp_weil_eta_eq_zero` | [`Track18.lean#L10118`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L10118) | **100% UNCONDITIONAL** sharp Weil bound: $\forall m \ge 1, \|S_m(\xi, 0)\| \le 3 p^{m/2}$ and $\|S_1(\xi, 0)\| \le 3\sqrt{p}$ ($\eta = 0, \xi \ne 0$, all smooth $E/\mathbb{F}_p$, $p \ge 5$). |
| Section 6 | `cofactor_one_expSum_sharp_weil` | [`Track18.lean#L10322`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L10322) | **100% UNCONDITIONAL** sharp Weil bound over $k \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}$ in explicit `Complex.exp (2πi · / p)` form for cofactor-1 prime-order curves satisfying explicit Hasse margins $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$. |
| Section 6 | `nist_type_a_neg3_expSum_sharp_weil` | [`Track18.lean#L10352`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L10352) | Specialization of `cofactor_one_expSum_sharp_weil` to general NIST-type $a = -3$ curves ($y^2 = x^3 - 3x + b$). |
| Section 6 | `secp256k1_expSum_sharp_weil_eta_ne_zero` | [`Track18.lean#L10366`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L10366) | **100% UNCONDITIONAL** sharp Weil bound $\le 4\sqrt{p}$ on Bitcoin's literal `Secp256k1` ($\eta \ne 0$, over `Icc 1 (n - 1)`). |
| Section 6 | `secp256k1_expSum_sharp_weil_eta_eq_zero` | [`Track18.lean#L10386`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L10386) | **100% UNCONDITIONAL** sharp Weil bound $\le 3\sqrt{p}$ on Bitcoin's literal `Secp256k1` ($\eta = 0, \xi \ne 0$, over `Icc 1 (n - 1)`). |
| Section 6 | `secp256k1_expSum_sharp_weil` | [`Track18.lean#L10406`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean#L10406) | **100% UNCONDITIONAL** unified sharp Weil bound ($\le 4\sqrt{p}$ if $\eta \ne 0$, $\le 3\sqrt{p}$ if $\eta = 0, \xi \ne 0$) on Bitcoin's literal `Secp256k1` in `Complex.exp (2πi (ξ x(kG) + η y(kG)) / p)` form over `k ∈ (Finset.univ : Finset (ZMod Secp256k1.n)).erase 0`. |

---

## 2. Verbatim `#print axioms` Audit Output

Captured directly from `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track18.lean` (exit code `0`, `0` warnings, `0` errors; all **26/26** status-table declarations):

```text
'RhoFloor.Frontier.Track18.bombieri_stepanov_langSheaf_master_assembly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.ArtinSchreierEllipticRing.artinSchreier_elliptic_affine_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.twistedEllipticCharSum_bombieri_even_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.twistedEllipticSumSeq_fence2_twists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.linearMap_trace_exact_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.EllipticCoordRing.quotTrace_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.EllipticCoordRing.quotTrace_X' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.EllipticCoordRing.quotTrace_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.AffPt.divIdeal_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.AffPt.exists_monic_of_divSum_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.AffPt.exists_divIdeal_eq_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.divEquivParam' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.divCharSum_eq_zero_of_eta_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.divCharSum_eq_zero_of_eta_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.twistedEllipticSumSeq_eq_fixPt_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.divCharSum_newton_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.exists_roots_of_newton_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.exists_Lpoly_roots_of_eta_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.exists_Lpoly_roots_of_eta_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.elliptic_expSum_sharp_weil_eta_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.elliptic_expSum_sharp_weil_eta_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.cofactor_one_expSum_sharp_weil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track18.nist_type_a_neg3_expSum_sharp_weil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.secp256k1_expSum_sharp_weil_eta_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.secp256k1_expSum_sharp_weil_eta_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track18.secp256k1_expSum_sharp_weil' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every single one of the **26/26** audited declarations depends **strictly** on the three standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
