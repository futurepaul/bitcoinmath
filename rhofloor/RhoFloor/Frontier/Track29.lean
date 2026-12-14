module

public import RhoFloor.ECPP
public import RhoFloor.Primality
public import RhoFloor.Secp256k1
public import RhoFloor.Secp384k1CurveFloor
public import RhoFloor.SemaevS3S4Identities
public import RhoFloor.SemaevPCGroebnerFloor
public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil

/-!
# Track 29 (Upgrades B7 + B8): Unconditional 384-Bit `secp384k1` ECPP Primality, Concrete Cofactor-1 Weil Bounds, & Zero-Hypothesis `secp384k1` / `NIST P-521` Seven-Shield Semaev PC Fortresses

This placeholder-free, kernel-verified, zero-heavy-Era-2-shard Lean 4 module (strictly within
`[propext, Classical.choice, Quot.sound]`, using ONLY 17 lightweight transitive `RhoFloor` modules)
completes **Upgrades B7 and B8** of the Cross-Era Audit:

### Attribution
- **Ben Carman's verified infrastructure (PRs #1–#5):**
  - PR #1 (`RhoFloor.BitcoinPQShrincsVsP521Floor`): `NIST P-521` MOV/twist/seed/roots/SSWU/CM improvements;
  - PR #2 (`RhoFloor.ECPP`, `RhoFloor.P521UnconditionalECPP`): Goldwasser–Kilian ECPP verifier & 76-step 521-bit `NIST P-521` primality / exact-order proofs;
  - PR #3 (`RhoFloor.SemaevS3S4Identities`, `RhoFloor.MersenneSwapAndMV8x`): Semaev `S₃`/`S₄` identities, `P-521` Waring rank-5, & Mersenne swap ranks;
  - PR #4 (`RhoFloor.P521UnconditionalWeil`, `RhoFloor.P521UnconditionalLang`): `NIST P-521` unconditional cofactor-1 Weil & all-`m` Lang sequence;
  - PR #5 (`RhoFloor.SemaevPCGroebnerFloor`): unconditional dynamic Polynomial Calculus degree & exponential sparse-size lower-bound engine.

### Scope & Honesty Statement
- All concrete `secp384k1` and `NIST P-521` Semaev `S₃` / `S₄` lower bounds proved here apply to
  **direct dynamic Polynomial Calculus refutations deriving `1`** for **radix-2 (`B = 2`)** affine
  factor-base encodings modulo monic digit polynomials with zero constant remainder (`rem a j 0 = 0`)
  and nonzero affine weights (`w i j ≠ 0`). The binomial Macaulay inequalities (`C(256, 67) > 2^{208}`,
  `C(288, 58) > 2^{204}`) count dense degree-layer monomial columns (they do not claim that every
  sparse Gröbner implementation materializes all dense columns, whereas the sparse monomial-size
  theorems lower-bound total nonzero monomials across all lines of any unbounded-degree dynamic PC
  refutation). None of these bounds apply to Ideal Proof Systems (IPS) augmented with fresh Tseitin
  extension variables.
- All post-quantum statements preserve the exact honest classical-vs-quantum boundary: `secp256k1`,
  `secp384k1`, and `NIST P-521` all fall to polynomial-time 2D Hidden-Subgroup Shor period finding
  in `BQP` (`500 · 521³ < 2^{37}` Toffolis), whereas `SHRINCS` / `SHA-256` satisfies oracle-model
  BBBV quantum query lower bounds (`2^{63}` / `2^{127}`) in `RhoFloor.BitcoinPQShrincsVsP521Floor`
  under its explicit state-separation hypothesis.

### Mathematical Contents
1. **Section 1 — Pocklington Base Primes (`32` nodes) & Multiplicative-Order Verifier:**
   Kernel-verified Pocklington chains down to `norm_num` primes `≤ 27,283`.
2. **Section 2 — Upgrade B7: Unconditional Primality for ALL 18 Giant `secp384k1` Primes:**
   Certifies EVERY prime parameter across ALL FIVE 384-bit `secp384k1` candidates (`callebtc384k1`,
   `roasbeefMain384k1`, `roasbeefSmallC384k1`, `roasbeefTwistOptB11`, `roasbeefLeanCert384k1`):
   all 5 field primes `c.p`, all 5 group orders `c.n`, all 5 quadratic-twist primes `qTw*`,
   `q373_twistOpt` (373-bit factor of `roasbeefTwistOptB11.n - 1`), `q333_leanCert` (333-bit factor
   of `roasbeefLeanCert384k1.n - 1`), and `q_calle_E1` (279-bit sextic twist `E₁` prime) using
   only **91 unique Goldwasser–Kilian ECPP steps** (5 literal-curve 1-step `c.n → c.p` links + 86
   Atkin–Morain CM-ECPP steps, exploiting the `D = -3` CM link `c.n → c.p` and the shared 351-bit
   `roasbeefMain` subchain!) plus 2 giant 1-step Pocklington certificates (`q373_twistOpt → n` and
   `q333_leanCert → n`).
3. **Section 3 — Concrete `j = 0` Jacobian Engine, Cofactor-1 `n < p` Hasse Closure, Exact 383-Bit
   MOV/Doubling Orders, Unconditional Cheon Immunity, & Unconditional Sharp Weil Bounds on ALL FIVE
   `secp384k1` Curves:**
   Exhibits explicit nonzero base points `G` (`x = 2, 4, 1, 1, 1`) with kernel-verified `c.n • G = 0`
   for all 5 curves, closing `#E(𝔽_p) = n`, cofactor `h = 1`, `⟨G⟩ = ⊤`, `ZMod n ≃ E(𝔽_p)`, exact
   383-bit MOV embedding degrees (`(n - 1) / 2 > 2^{382}`), unconditional Cheon `n - 1` floor
   (`> 2^{186}`, `> 2^{56}×` over `callebtc`), and unconditional sharp Weil exponential-sum bounds
   (`≤ 4√p` / `≤ 3√p`) across all 5 literal 384-bit curves.
4. **Section 4 — Upgrade B8: Unconditional Radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Direct
   Dynamic PC Degree, Dense Macaulay Layer Counts & Exponential Sparse Monomial-Size Lower Bounds
   on ALL FIVE `secp384k1` Curves:**
   - `S₃` (`k = 128`): total-degree PC locked at `D = 66` (required `≥ 67`), multidegree locked at
     `(64, 64)`, dense Macaulay layer count `C(256, 67) > 2^{208} > 2^{207} > 2^{192}`, sparse
     PC monomial size `≥ 17,046,077,302,411` (`> 2^{43}`, `log₂ ≈ 43.95`).
   - `S₄` (`k = 96`): total-degree PC locked at `D = 57` (required `≥ 58`), multidegree locked at
     `(49, 49, 49)`, dense Macaulay layer count `C(288, 58) > 2^{204} > 2^{192}`, sparse PC
     monomial size `≥ 26,981,184,434,653,034,496` (`> 2^{64}`, `log₂ ≈ 64.55`).
5. **Section 5 — Zero-Hypothesis `roasbeefTwistOptB11` (`secp384k1`) Seven-Shield Semaev PC Fortress
   (plus companion Shoup GGM `> 2^{191}` and Pointcheval–Stern Schnorr EUF-CMA reduction theorems).**
6. **Section 6 — Zero-Hypothesis `NIST P-521` Seven-Shield Semaev PC Fortress (plus companion
   Shoup GGM `> 2^{260}` & Schnorr EUF-CMA reduction theorems, and ideal Shor scaling comparisons).**
7. **Section 7 — Cross-Curve Unconditional Numeric Ladder (`secp256k1 → secp384k1 → NIST P-521`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.Frontier.Track29

open scoped BigOperators Classical ENNReal
open RhoFloor.ECPP
open RhoFloor.Primality
open RhoFloor.Secp256k1
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.SemaevS3S4Identities
open RhoFloor.SemaevPCGroebnerFloor
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.AIGenericFloor
open RhoFloor.GLVGenericVise
open RhoFloor.Frontier.Track18
open OracleComp OracleSpec GroupModel DiffieHellman

/-! ## Section 1: Pocklington Base Primes (`32` Nodes) & Multiplicative-Order Helper -/

private theorem pock_prime_123737 : Nat.Prime 123737 := by
  apply pocklington_single 17 123737 2 15467 1
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_128173 : Nat.Prime 128173 := by
  apply pocklington_single 17 128173 2 971 1
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_182201 : Nat.Prime 182201 := by
  apply pocklington_single 18 182201 2 911 1
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_194809 : Nat.Prime 194809 := by
  apply pocklington_single 18 194809 2 8117 1
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_436529 : Nat.Prime 436529 := by
  apply pocklington_single 19 436529 2 27283 1
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_461507 : Nat.Prime 461507 := by
  apply pocklington_prime 19 461507 2 [(109, 1), (73, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem pock_prime_625517 : Nat.Prime 625517 := by
  apply pocklington_prime 20 625517 2 [(443, 1), (353, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem pock_prime_771079 : Nat.Prime 771079 := by
  apply pocklington_single 20 771079 2 1669 1
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_1559303 : Nat.Prime 1559303 := by
  apply pocklington_prime 21 1559303 2 [(139, 1), (79, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem pock_prime_1948091 : Nat.Prime 1948091 := by
  apply pocklington_single 21 1948091 2 194809 1
    (by decide) (by decide) pock_prime_194809
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_2820737 : Nat.Prime 2820737 := by
  apply pocklington_single 22 2820737 2 22037 1
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_3692057 : Nat.Prime 3692057 := by
  apply pocklington_single 22 3692057 2 461507 1
    (by decide) (by decide) pock_prime_461507
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_15460919 : Nat.Prime 15460919 := by
  apply pocklington_single 24 15460919 2 6823 1
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_30609769 : Nat.Prime 30609769 := by
  apply pocklington_single 25 30609769 2 182201 1
    (by decide) (by decide) pock_prime_182201
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_95993483 : Nat.Prime 95993483 := by
  apply pocklington_single 27 95993483 2 3692057 1
    (by decide) (by decide) pock_prime_3692057
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_2142683831 : Nat.Prime 2142683831 := by
  apply pocklington_single 31 2142683831 2 30609769 1
    (by decide) (by decide) pock_prime_30609769
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_4285367663 : Nat.Prime 4285367663 := by
  apply pocklington_single 32 4285367663 2 2142683831 1
    (by decide) (by decide) pock_prime_2142683831
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_8716611073 : Nat.Prime 8716611073 := by
  apply pocklington_single 34 8716611073 2 436529 1
    (by decide) (by decide) pock_prime_436529
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_19956137141 : Nat.Prime 19956137141 := by
  apply pocklington_prime 35 19956137141 2 [(22741, 1), (89, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem pock_prime_159649097129 : Nat.Prime 159649097129 := by
  apply pocklington_single 38 159649097129 2 19956137141 1
    (by decide) (by decide) pock_prime_19956137141
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_262621796611 : Nat.Prime 262621796611 := by
  apply pocklington_single 38 262621796611 2 771079 1
    (by decide) (by decide) pock_prime_771079
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_4035182051389 : Nat.Prime 4035182051389 := by
  apply pocklington_single 42 4035182051389 2 95993483 1
    (by decide) (by decide) pock_prime_95993483
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_7911772959359 : Nat.Prime 7911772959359 := by
  apply pocklington_prime 43 7911772959359 2 [(625517, 1), (17, 2)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl
    · exact pock_prime_625517
    · norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem pock_prime_13453648439827 : Nat.Prime 13453648439827 := by
  apply pocklington_prime 44 13453648439827 2 [(128173, 1), (1601, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl
    · exact pock_prime_128173
    · norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem pock_prime_23741046200867 : Nat.Prime 23741046200867 := by
  apply pocklington_prime 45 23741046200867 2 [(1559303, 1), (6791, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl
    · exact pock_prime_1559303
    · norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem pock_prime_114832118647891 : Nat.Prime 114832118647891 := by
  apply pocklington_prime 47 114832118647891 2 [(2820737, 1), (19, 2)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl
    · exact pock_prime_2820737
    · norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem pock_prime_453810464543809 : Nat.Prime 453810464543809 := by
  apply pocklington_single 49 453810464543809 2 262621796611 1
    (by decide) (by decide) pock_prime_262621796611
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_1957936527190057 : Nat.Prime 1957936527190057 := by
  apply pocklington_single 51 1957936527190057 2 159649097129 1
    (by decide) (by decide) pock_prime_159649097129
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_8259890969570797 : Nat.Prime 8259890969570797 := by
  apply pocklington_single 53 8259890969570797 2 7911772959359 1
    (by decide) (by decide) pock_prime_7911772959359
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_14883822572877341 : Nat.Prime 14883822572877341 := by
  apply pocklington_prime 54 14883822572877341 2 [(15460919, 1), (123737, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl
    · exact pock_prime_15460919
    · exact pock_prime_123737
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem pock_prime_17599002215907859 : Nat.Prime 17599002215907859 := by
  apply pocklington_single 54 17599002215907859 2 4285367663 1
    (by decide) (by decide) pock_prime_4285367663
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pock_prime_35242857489421027 : Nat.Prime 35242857489421027 := by
  apply pocklington_single 55 35242857489421027 2 1957936527190057 1
    (by decide) (by decide) pock_prime_1957936527190057
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Reusable exact multiplicative-order certificate `orderOf (a : ZMod m) = d` given a complete
prime-power factorization `factorProd qs = d`, `a^d ≡ 1 (mod m)`, and `a^(d / q) ≢ 1 (mod m)` for
every prime `q ∈ qs`. -/
private theorem orderOf_eq_of_factorProd {m a d fuel : ℕ}
    (hm : 1 < m) (hd : 0 < d) (hfuel : d < 2 ^ fuel)
    (qs : List (ℕ × ℕ)) (hprod : factorProd qs = d)
    (hprimes : ∀ p ∈ qs, p.1.Prime)
    (hpow1 : powModFuel fuel a d m = 1)
    (hpow_ne : ∀ p ∈ qs,
      powModFuel fuel a (d / p.1) m ≠ 1 ∧ powModFuel fuel a (d / p.1) m < m) :
    orderOf (a : ZMod m) = d := by
  have : NeZero m := ⟨by omega⟩
  have h1 : (a : ZMod m) ^ d = 1 := by
    have hc := powModFuel_cast_zmod (fuel := fuel) (a := a) (e := d) (m := m) hfuel (dvd_refl _)
    rw [hpow1] at hc
    simpa using hc.symm
  have hdvd : orderOf (a : ZMod m) ∣ d := orderOf_dvd_of_pow_eq_one h1
  have hord_pos : 0 < orderOf (a : ZMod m) := Nat.pos_of_dvd_of_pos hdvd hd
  apply Nat.dvd_antisymm hdvd
  rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
  intro q
  by_cases hqd : d.factorization q = 0
  · simp [hqd]
  · have hq_mem : q ∈ d.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hqd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_d : q ∣ d := Nat.dvd_of_mem_primeFactors hq_mem
    by_contra hlt
    push Not at hlt
    have hdvd_div : orderOf (a : ZMod m) ∣ d / q := by
      have hdiv_ne : d / q ≠ 0 :=
        Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hd hq_dvd_d) hq_prime.pos)
      rw [← Nat.factorization_le_iff_dvd (by omega) hdiv_ne]
      intro t
      have ht_le : (orderOf (a : ZMod m)).factorization t ≤ d.factorization t :=
        (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hdvd t
      rw [Nat.factorization_div hq_dvd_d]
      simp only [Finsupp.tsub_apply, hq_prime.factorization]
      by_cases htq : t = q
      · subst htq; simp; omega
      · rw [Finsupp.single_eq_of_ne htq]; simpa using ht_le
    have hpow_q : (a : ZMod m) ^ (d / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_div
    have hq_dvd_F : q ∣ factorProd qs := hprod.symm ▸ hq_dvd_d
    obtain ⟨e, hmem⟩ := prime_dvd_factorProd hq_prime hq_dvd_F hprimes
    obtain ⟨hne1, hltm⟩ := hpow_ne (q, e) hmem
    have hc := powModFuel_cast_zmod (fuel := fuel) (a := a) (e := d / q) (m := m)
      (lt_of_le_of_lt (Nat.div_le_self d q) hfuel) (dvd_refl _)
    rw [hpow_q] at hc
    have hv := congrArg ZMod.val hc
    have hv1 : (1 : ZMod m).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt hm]
    rw [ZMod.val_natCast_of_lt hltm, hv1] at hv
    exact hne1 hv

/-! ## Section 2: Upgrade B7 — Unconditional ECPP & Pocklington Primality of All 18 Giant `secp384k1` Primes -/

/-- Exact 333-bit largest prime factor of `roasbeefLeanCert384k1.n - 1`
(`n - 1 = 4 * 3 * 7 * 1571 * 15937 * 1948091 * q333_leanCert`). -/
def q333_leanCert : ℕ :=
  9617164646824619166095779583336927625023559635819942655277338272555619476217081914292673686176262571

/-! ### 2A. `Roasbeef Twist-Optimal b=11`: `q373_twistOpt`, `n`, `p`, & `qTwRoasbeefTwistOpt` -/

private theorem ecpp_q373_s8 : Nat.Prime 177847758260999692846843279 := by
  exact ecpp_step_of_check
    177847758260999692846843279
    0
    1
    68418352583632142825164453
    107265168238795123391898190
    10105559172
    17599002215907859
    34 54 (by decide) pock_prime_17599002215907859

private theorem ecpp_q373_s7 : Nat.Prime 65000510080263195861761062498951 := by
  exact ecpp_step_of_check
    65000510080263195861761062498951
    0
    1
    27232964245351658103488185766783
    24642325290226140653162887216284
    365484
    177847758260999692846843279
    19 88 (by decide) ecpp_q373_s8

private theorem ecpp_q373_s6 : Nat.Prime 154676464851811815699139769189594383662821 := by
  exact ecpp_step_of_check
    154676464851811815699139769189594383662821
    9045407301275544777727471882432420097238
    6030271534183696518484981254954946731492
    48087856954276617820980075075433729401143
    112435091167798886384325790053932479882714
    2379619247
    65000510080263195861761062498951
    32 106 (by decide) ecpp_q373_s7

private theorem ecpp_q373_s5 : Nat.Prime 284700364461598579524023260625602484061277167065069896861 := by
  exact ecpp_step_of_check
    284700364461598579524023260625602484061277167065069896861
    2
    0
    156126250318812720643740442415707049723623292638700516633
    228379197882391405523733616132320926399229612348615600771
    1840618511254162
    154676464851811815699139769189594383662821
    51 137 (by decide) ecpp_q373_s6

private theorem ecpp_q373_s4 : Nat.Prime 1210005330175738479362298679742295820400499318099825910549867232047 := by
  exact ecpp_step_of_check
    1210005330175738479362298679742295820400499318099825910549867232047
    0
    243
    66081483385135532860166131904830513854530699565015580478655261787
    720127765641545581161607640889164149881841689629642632162907501904
    4250101093
    284700364461598579524023260625602484061277167065069896861
    32 188 (by decide) ecpp_q373_s5

private theorem ecpp_q373_s3 : Nat.Prime 386144692176298393323249964486313154275425264497896774065681113382685612195069502246631 := by
  exact ecpp_step_of_check
    386144692176298393323249964486313154275425264497896774065681113382685612195069502246631
    76655810877298567876786171057579791294008354918877467207843931599160223571191904898679
    179818771310298509692274102200490912287813991445217236160456325527002019779151104014663
    358035097381629461227896813236193790266935098191373838354888409376744511286563116224204
    99956994137524809160246936407900624560421322565069811188593802801017994580229572615516
    319126438988674205436
    1210005330175738479362298679742295820400499318099825910549867232047
    69 220 (by decide) ecpp_q373_s4

private theorem ecpp_q373_s2 : Nat.Prime 2495741766436945277754593015930418211061857059089677827727177230650420967698082160731543073842532837 := by
  exact ecpp_step_of_check
    2495741766436945277754593015930418211061857059089677827727177230650420967698082160731543073842532837
    0
    16
    2188569625536848265891322797295902563149449559621664363457375238696389318436364988949248032584122391
    650040623719800360296776129515158651789749968853273753379399308768517363376136269258019042237225430
    6463229501799
    386144692176298393323249964486313154275425264497896774065681113382685612195069502246631
    43 288 (by decide) ecpp_q373_s3

private theorem ecpp_q373_s1 : Nat.Prime 4722819427458719833304181848288942832121116267625411021914314787573558944457338340102854285686652668650577 := by
  exact ecpp_step_of_check
    4722819427458719833304181848288942832121116267625411021914314787573558944457338340102854285686652668650577
    2008288905414230775645589071216641000305294126257296655250896897420441688306443580233712367624339961763567
    397203781435809474413054439670212891522825397357107488283903274636727035078360813975235511165596314344454
    1555601021350984432553599135366765751943195922474768375167985408822208806430156652485626239616488974144075
    2686350531255965505508888912426154147564397271258682196261460288892518476061174504995956881960569939929741
    1892351
    2495741766436945277754593015930418211061857059089677827727177230650420967698082160731543073842532837
    21 331 (by decide) ecpp_q373_s2

/-- **Unconditional 9-Step ECPP Primality of `q373_twistOpt` (373-bit prime factor of `roasbeefTwistOptB11.n - 1`).** -/
theorem q373_twistOpt_prime : Nat.Prime q373_twistOpt := by
  exact ecpp_step_of_check
    q373_twistOpt
    1413211006441037710964175291804426679919560960655675686246700051059648987829740929738442251595862266908471056486
    6526325222603900312451037510316275071913457203711698568034092797684132702980910914597893729800267459588721799225
    3181767902236473852835476463884862969952063937702118001595394681043303902499108739728499409504027434169318746135
    1888165345634158045768892516186437809834529315385960763215930090118536069232964086595431881214008718100797646865
    3547151
    4722819427458719833304181848288942832121116267625411021914314787573558944457338340102854285686652668650577
    22 352 (by decide) ecpp_q373_s1

/-- **Unconditional 1-Step Pocklington Primality of `roasbeefTwistOptB11.n` (384-bit group order):**
Discharged directly from `q373_twistOpt_prime` (`q373_twistOpt ∣ n - 1` and `q373_twistOpt² > n`)! -/
theorem roasbeefTwistOptB11_n_prime : Nat.Prime roasbeefTwistOptB11.n := by
  apply pocklington_single 384 roasbeefTwistOptB11.n 2 q373_twistOpt 1
    (by decide) (by decide) q373_twistOpt_prime
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Unconditional 1-Step Literal-Curve ECPP Primality of `roasbeefTwistOptB11.p` (`2^384 - 3474933`):**
Proved directly on `y² = x³ + 11` (`s = 1, q = n, G_x = 2`) from `roasbeefTwistOptB11_n_prime`! -/
theorem roasbeefTwistOptB11_p_prime : Nat.Prime roasbeefTwistOptB11.p := by
  exact ecpp_step_of_check
    roasbeefTwistOptB11.p
    0
    11
    2
    37397767809809652435105539740328135431233953391504884757485441989259737835337178682533918210135092104262620844329686
    1
    roasbeefTwistOptB11.n
    1 384 (by decide) roasbeefTwistOptB11_n_prime

private theorem ecpp_qtw_twopt_s8 : Nat.Prime 657151220233038685606330133 := by
  exact ecpp_step_of_check
    657151220233038685606330133
    2
    0
    391102179123482913978267678
    395524087464039007931548139
    44152046090
    14883822572877341
    36 54 (by decide) pock_prime_14883822572877341

private theorem ecpp_qtw_twopt_s7 : Nat.Prime 34994386787632077670124590605364193465397613 := by
  exact ecpp_step_of_check
    34994386787632077670124590605364193465397613
    4
    0
    18668251625931087440439840916140495143689134
    16990550172128952921866357492161222528597327
    53251650016296680
    657151220233038685606330133
    56 90 (by decide) ecpp_qtw_twopt_s8

private theorem ecpp_qtw_twopt_s6 : Nat.Prime 15376528877450746374437932417172811502582397465466543257 := by
  exact ecpp_step_of_check
    15376528877450746374437932417172811502582397465466543257
    2683979886323997811495520555863629492883390582222974090
    5367959772647995622991041111727258985766781164445948180
    7768552641288838447693825681939080847059082470512948924
    3256976890583770434499477565130867809336854316710010872
    439399866349
    34994386787632077670124590605364193465397613
    39 145 (by decide) ecpp_qtw_twopt_s7

private theorem ecpp_qtw_twopt_s5 : Nat.Prime 110429892602725842257995496676690362206291238380635597601919644429861 := by
  exact ecpp_step_of_check
    110429892602725842257995496676690362206291238380635597601919644429861
    83795595685556344125269310094186193214050308901075991501271121654567
    19053766256128948664181041170560674740603126473838795133540866293091
    5073693539534910556930516131870913747139685604316306280389797669038
    3850488991432881013452948283409304286895557554771457397508558678972
    7181717895036
    15376528877450746374437932417172811502582397465466543257
    43 184 (by decide) ecpp_qtw_twopt_s6

private theorem ecpp_qtw_twopt_s4 : Nat.Prime 6206657978131674900231890122613027980591148655588018656645030751271525246132789 := by
  exact ecpp_step_of_check
    6206657978131674900231890122613027980591148655588018656645030751271525246132789
    229182482745583976650548386022271183112263678802207525525118663965214108262479
    152788321830389317767032257348180788741509119201471683683412442643476072174986
    4816883357918923751188520796919364921694106210380937231460930050236095868668538
    1535991921399619846639864994518738557921188350116069879656907542721056120866582
    56204509774
    110429892602725842257995496676690362206291238380635597601919644429861
    36 227 (by decide) ecpp_qtw_twopt_s5

private theorem ecpp_qtw_twopt_s3 : Nat.Prime 1052991338872194801442285028998258552515151701816098014017154365943774312098076232884148068789 := by
  exact ecpp_step_of_check
    1052991338872194801442285028998258552515151701816098014017154365943774312098076232884148068789
    73200945316424479346496224016627894504473537767090387107395636908898218818889466187249740573
    750794856125746187192520835343257631346416826388792267416366668568448353944643799380931872908
    533514360401390153987570239360363402947815604539729690383685572787835804594875583083241557098
    239535364203504601878077573345442085177202813652650470741682023589305596496954999190609180550
    169655125605804
    6206657978131674900231890122613027980591148655588018656645030751271525246132789
    48 262 (by decide) ecpp_qtw_twopt_s4

private theorem ecpp_qtw_twopt_s2 : Nat.Prime 6317948033233168808653710173989551315090910210867745141117458315893256819147501331347454735981 := by
  exact ecpp_step_of_check
    6317948033233168808653710173989551315090910210867745141117458315893256819147501331347454735981
    1952663020369084510376223692089459366702280624901212234848193436486711207093641331026269572289
    5513740702401502212686622577386007121195460557179304917310434501586645350827428441582482872180
    3953787030832649088695429439013304466353259630258190245098294373595012059939445910123453863438
    123097451556383252838124817946518327254787696148425606990820611752328577955204041320343593832
    6
    1052991338872194801442285028998258552515151701816098014017154365943774312098076232884148068789
    3 310 (by decide) ecpp_qtw_twopt_s3

private theorem ecpp_qtw_twopt_s1 : Nat.Prime 9596963062481183420344985754290128447623092610312161190155705018047785598533072980178345025628399 := by
  exact ecpp_step_of_check
    9596963062481183420344985754290128447623092610312161190155705018047785598533072980178345025628399
    449881848059042960661715378651734864733814684145418069381388552470893078151272048669897751047701
    3498908919533089780556138837197866059030240659534332442972827374329857251611872359172713509241267
    6761401335643501770732633458855466639731354140887978169081841308411661997105642524162558489310670
    7095031152705105658569187157889597878288250748932507950096235935743794269163563822910165257022818
    1519
    6317948033233168808653710173989551315090910210867745141117458315893256819147501331347454735981
    11 312 (by decide) ecpp_qtw_twopt_s2

/-- **Unconditional 9-Step ECPP Primality of `qTwRoasbeefTwistOpt` (383-bit quadratic-twist prime of `roasbeefTwistOptB11`).** -/
theorem qTwRoasbeefTwistOpt_prime : Nat.Prime qTwRoasbeefTwistOpt := by
  exact ecpp_step_of_check
    qTwRoasbeefTwistOpt
    8547525153715204485203389651353905640255393175074514885640490517443854355608469951637738068021424803185185159416584
    1320349413988527522104588645331091115161402197775738071765604226271814900459844951879000189369163180979825349828577
    439819866899393912995181168790193485659651099723709225704874161829129422254746269769736514257247918789235435254251
    9362700854929527629966407284340244080782282839793610678361466345794774025681924580982040605621342987277513253507641
    1368558155320145892
    9596963062481183420344985754290128447623092610312161190155705018047785598533072980178345025628399
    61 323 (by decide) ecpp_qtw_twopt_s1

/-! ### 2B. `callebtc/secp384k1`: `n`, `p`, `qTwCallebtc`, & `q_calle_E1` -/

private theorem ecpp_calle_n_s7 : Nat.Prime 3035509931227008398101 := by
  exact ecpp_step_of_check
    3035509931227008398101
    0
    1
    3908854932738189231
    395481360306527466928
    367500
    8259890969570797
    19 53 (by decide) pock_prime_8259890969570797

private theorem ecpp_calle_n_s6 : Nat.Prime 559311306433433404106471365291 := by
  exact ecpp_step_of_check
    559311306433433404106471365291
    363996247043980469339132158362
    242664164695986979559421438908
    501852508051168628718172229314
    326790951564395811635096657502
    184256128
    3035509931227008398101
    28 72 (by decide) ecpp_calle_n_s7

private theorem ecpp_calle_n_s5 : Nat.Prime 2780096659878182793624756634868500331261869 := by
  exact ecpp_step_of_check
    2780096659878182793624756634868500331261869
    0
    8
    2694084533205344812262381178870234258126826
    1545186059381931795507600085402546965090153
    4970571179056
    559311306433433404106471365291
    43 99 (by decide) ecpp_calle_n_s6

private theorem ecpp_calle_n_s4 : Nat.Prime 25256589976056392808019390801661866367889429845395697953 := by
  exact ecpp_step_of_check
    25256589976056392808019390801661866367889429845395697953
    0
    25
    19165781406858403690649947553218248765384937764604914010
    9485043018864675731881490207911941517141243754506235570
    9084788432199
    2780096659878182793624756634868500331261869
    44 141 (by decide) ecpp_calle_n_s5

private theorem ecpp_calle_n_s3 : Nat.Prime 3291497217886239394369451560734490989177730148856262701446237250819987913 := by
  exact ecpp_step_of_check
    3291497217886239394369451560734490989177730148856262701446237250819987913
    5
    0
    66658741191826446401607053569645129232558982508680488651269673311614546
    2673150028516548755382314746762536399041366955482064371269866893382079075
    130322312751112706
    25256589976056392808019390801661866367889429845395697953
    57 185 (by decide) ecpp_calle_n_s4

private theorem ecpp_calle_n_s2 : Nat.Prime 8044556400365428866742126039666560935169492165054639152182780155576450905965179399370313 := by
  exact ecpp_step_of_check
    8044556400365428866742126039666560935169492165054639152182780155576450905965179399370313
    9
    0
    1672887790287559687910510493019643246130190546092750227559726926632753405980728985356476
    4136945311726917385115670171045755559580902489792537378412607879819234648986557814987990
    2444041683113300
    3291497217886239394369451560734490989177730148856262701446237250819987913
    52 241 (by decide) ecpp_calle_n_s3

private theorem ecpp_calle_n_s1 : Nat.Prime 461519297192127527841754666880274695541106809683623089190988237878514069860630279741297302589942619046221 := by
  exact ecpp_step_of_check
    461519297192127527841754666880274695541106809683623089190988237878514069860630279741297302589942619046221
    359476175451014060944682954058965159887224317472942593761522402432278858210311901287283282026395902199182
    239650783634009373963121969372643439924816211648628395841014934954852572140207934191522188017597268132788
    252844954289321557354698296193744665104870585228706850403926358830710964609342939354588646571512974799602
    402810733826409851935671962680904544287528881358278404139972361774345432441322914955044243741504982400595
    57370384919069339
    8044556400365428866742126039666560935169492165054639152182780155576450905965179399370313
    56 293 (by decide) ecpp_calle_n_s2

/-- **Unconditional 8-Step ECPP Primality of `callebtc384k1.n` (384-bit group order).** -/
theorem callebtc384k1_n_prime : Nat.Prime callebtc384k1.n := by
  exact ecpp_step_of_check
    callebtc384k1.n
    37664978532931893885230375098443006407338495217819357454660326464882845570992320757334338747464593514231162774537244
    35927950869469308558181710096742399009597251165173268241381605913525290443740713672299959475755687984762945676800977
    28538627734367561040579004017057847760903702904842170846274597702669857494959928370565045598765727463079383236638755
    6537585716951106349194370402956198879627203872615707436944096468542013174404167673386103399210304349194726082498682
    85374558412
    461519297192127527841754666880274695541106809683623089190988237878514069860630279741297302589942619046221
    37 348 (by decide) ecpp_calle_n_s1

/-- **Unconditional 1-Step Literal-Curve ECPP Primality of `callebtc384k1.p` (`2^384 - 25454517`):**
Proved directly on `y² = x³ + 10` (`s = 1, q = n, G_x = 4`) from `callebtc384k1_n_prime`! -/
theorem callebtc384k1_p_prime : Nat.Prime callebtc384k1.p := by
  exact ecpp_step_of_check
    callebtc384k1.p
    0
    10
    4
    28932986600017644490200587387526711123108215001712462470246128541483392391400910083434324393245392184325488523663774
    1
    callebtc384k1.n
    1 384 (by decide) callebtc384k1_n_prime

private theorem ecpp_qtw_calle_s7 : Nat.Prime 315471021912004919 := by
  exact ecpp_step_of_check
    315471021912004919
    260388779990861201
    278749527297909107
    129568124502291813
    213074818521058221
    13288
    23741046200867
    14 45 (by decide) pock_prime_23741046200867

private theorem ecpp_qtw_calle_s6 : Nat.Prime 272944650170866383319526895731 := by
  exact ecpp_step_of_check
    272944650170866383319526895731
    239016465455749411738064368792
    136725520493754960104401227902
    205648988052120904901701418978
    18110369511325943697068873977
    865197216900
    315471021912004919
    40 59 (by decide) ecpp_qtw_calle_s7

private theorem ecpp_qtw_calle_s5 : Nat.Prime 6875224427502614623889831578784405115551731787 := by
  exact ecpp_step_of_check
    6875224427502614623889831578784405115551731787
    2177970389048073605179184134143245936669765650
    6035463211033792152712677141951767368147664958
    1308408598876161646754210259319997881433697763
    2223156565111569352677864302459392646458665585
    25189079262768652
    272944650170866383319526895731
    55 98 (by decide) ecpp_qtw_calle_s6

private theorem ecpp_qtw_calle_s4 : Nat.Prime 713748006081489966086822734864416266397357954004218456497 := by
  exact ecpp_step_of_check
    713748006081489966086822734864416266397357954004218456497
    154932313008412478723855769905633957640984936212418477567
    103288208672274985815903846603755971760656624141612318378
    384181162767876947337782402485443657460539215014644934029
    699154784431600401514082970173541017402694053816839110075
    103814502873
    6875224427502614623889831578784405115551731787
    37 153 (by decide) ecpp_qtw_calle_s5

private theorem ecpp_qtw_calle_s3 : Nat.Prime 4740683124012817427297645515632817443046709813698818627563150244256879 := by
  exact ecpp_step_of_check
    4740683124012817427297645515632817443046709813698818627563150244256879
    1375477570692545621963513363470502906517859852648162761442099747727869
    2497212755132636223741557414191274418694143172998381383482449913237539
    3675962004575312770507052310548389010621412420120656957656046315296797
    3763122900269258064037737089852494283227242029770687172653731041917268
    6641956381832
    713748006081489966086822734864416266397357954004218456497
    43 189 (by decide) ecpp_qtw_calle_s4

private theorem ecpp_qtw_calle_s2 : Nat.Prime 4084130304709450673080946513668132236612516872346067555445477956701826698882005473 := by
  exact ecpp_step_of_check
    4084130304709450673080946513668132236612516872346067555445477956701826698882005473
    335486625281399614904614919027775960288049760841876756020993514895651404598486959
    223657750187599743269743279351850640192033173894584504013995676597100936398991306
    1811063948249781191187771608561909800313620302643947295354325390701862493557694422
    3838074641995797111843201434460057581196878906422953838408684184328082104906762013
    861506706496
    4740683124012817427297645515632817443046709813698818627563150244256879
    40 232 (by decide) ecpp_qtw_calle_s3

private theorem ecpp_qtw_calle_s1 : Nat.Prime 213411954957837146559222240525673746183477941232019051189142501289857313662241288773060751342616937 := by
  exact ecpp_step_of_check
    213411954957837146559222240525673746183477941232019051189142501289857313662241288773060751342616937
    112644423029424938278263299416723104016965859872982250862850868437540997205702541101311231417716278
    11876891101012729997304358307772461850453778513945450536559235585224680749163793429561711492815619
    133516366371967984712323079744488467831319822757894710131769452950091589774279529902263284727166356
    72882632511998270013147621072153859164451703683535077499115449870195255590967070359181875302863239
    52253953482274973
    4084130304709450673080946513668132236612516872346067555445477956701826698882005473
    56 272 (by decide) ecpp_qtw_calle_s2

/-- **Unconditional 8-Step ECPP Primality of `qTwCallebtc` (383-bit quadratic-twist prime of `callebtc384k1`).** -/
theorem qTwCallebtc_prime : Nat.Prime qTwCallebtc := by
  exact ecpp_step_of_check
    qTwCallebtc
    8175246183605657251527283830301906265679809848633987233827924922882019093638707810231458108593116552764443671779916
    1072163433915496032987184764629758198777679980148719637223334416115674635231305942325437128995818564296976219249823
    12664223025891927597372811560848233874741453090292322419703780977363099750236774569574197086091234546683289925531466
    589357413387399585272872663305396404542797130786135807402339592468172023717976246219094122020782344601170442310559
    61542953711565282
    213411954957837146559222240525673746183477941232019051189142501289857313662241288773060751342616937
    56 327 (by decide) ecpp_qtw_calle_s1

private theorem ecpp_q_calle_e1_s6 : Nat.Prime 17922963912677443579 := by
  exact ecpp_step_of_check
    17922963912677443579
    0
    4
    7859302989516111168
    6445651455080071024
    1332201
    13453648439827
    21 44 (by decide) pock_prime_13453648439827

private theorem ecpp_q_calle_e1_s5 : Nat.Prime 4078208943893567027287869523711 := by
  exact ecpp_step_of_check
    4078208943893567027287869523711
    0
    1
    1301481705828614006253559054892
    365135353068549373835600170198
    227540989524
    17922963912677443579
    38 64 (by decide) ecpp_q_calle_e1_s6

private theorem ecpp_q_calle_e1_s4 : Nat.Prime 36610630816088637529197009988513996977049 := by
  exact ecpp_step_of_check
    36610630816088637529197009988513996977049
    0
    16807
    11941463539264672425441056690180573544875
    10398039225662782963324045872517976548372
    8977134649
    4078208943893567027287869523711
    34 102 (by decide) ecpp_q_calle_e1_s5

private theorem ecpp_q_calle_e1_s3 : Nat.Prime 71441769294735926780231494345059649427187233649584509 := by
  exact ecpp_step_of_check
    71441769294735926780231494345059649427187233649584509
    0
    32
    33747086361694712464725253030236684349802441884154254
    30749737466331746588722315804636547363939447777393500
    1951394108821
    36610630816088637529197009988513996977049
    41 135 (by decide) ecpp_q_calle_e1_s4

private theorem ecpp_q_calle_e1_s2 : Nat.Prime 1564683175558914635870217647876646231211616536093491770737697203051 := by
  exact ecpp_step_of_check
    1564683175558914635870217647876646231211616536093491770737697203051
    0
    16
    330429818280445864061451083433648408430910760003616740584636018064
    460097021186327390285466025203434499641100211148028196461871174134
    21901517711631
    71441769294735926780231494345059649427187233649584509
    45 176 (by decide) ecpp_q_calle_e1_s3

private theorem ecpp_q_calle_e1_s1 : Nat.Prime 11383937501520989991432289038028095877668814215700092598784342970410590425517 := by
  exact ecpp_step_of_check
    11383937501520989991432289038028095877668814215700092598784342970410590425517
    6218880303056663025013487665098549751253268128523976759400515243525993636407
    8291840404075550700017983553464733001671024171365302345867353658034658181876
    1916883911022250729914314132149934795518171187574038704313331815809024661885
    8692485082151375280262833011546836360802211851294144019489187194916827307394
    7275554361
    1564683175558914635870217647876646231211616536093491770737697203051
    33 220 (by decide) ecpp_q_calle_e1_s2

/-- **Unconditional 7-Step ECPP Primality of `q_calle_E1` (279-bit sextic-twist `E₁` prime of `callebtc384k1`).** -/
theorem q_calle_E1_prime : Nat.Prime q_calle_E1 := by
  exact ecpp_step_of_check
    q_calle_E1
    285345948102438411681531945890544575210313417187163350838042695491286570349386403151
    190230632068292274454354630593696383473542278124775567225361796994191046899590935434
    613052684273084020350238055532472478556365699698111593412721456631968755982065875465
    115032448904041948715602710975245145440733021721048910708290002018162102137350502370
    55678100
    11383937501520989991432289038028095877668814215700092598784342970410590425517
    26 253 (by decide) ecpp_q_calle_e1_s1

/-! ### 2C. `Roasbeef Main`: `n`, `p`, & `qTwRoasbeefMain` (Sharing 351-Bit CM Tail!) -/

private theorem ecpp_main_n_s9 : Nat.Prime 4256358565037760028930123711 := by
  exact ecpp_step_of_check
    4256358565037760028930123711
    0
    3
    2346655915711321703645196528
    1652481502982964423593480153
    120772232113
    35242857489421027
    37 55 (by decide) pock_prime_35242857489421027

private theorem ecpp_main_n_s8 : Nat.Prime 3870669817628330930485958858463558963769 := by
  exact ecpp_step_of_check
    3870669817628330930485958858463558963769
    0
    16807
    3083379294406147851843081412133224063323
    620210143189698081181926231141608928486
    909385278163
    4256358565037760028930123711
    40 92 (by decide) ecpp_main_n_s9

private theorem ecpp_main_n_s7 : Nat.Prime 31290291383135124842502353110384119057738748209651839 := by
  exact ecpp_step_of_check
    31290291383135124842502353110384119057738748209651839
    7138801621162353160850173267200630715933039665251575
    25619395336198318668901684251723166515781191916602276
    19451779133183316429415929260670863548372313811559804
    20939623911615861666622454505275858182742689497514408
    8083947445124
    3870669817628330930485958858463558963769
    43 132 (by decide) ecpp_main_n_s8

private theorem ecpp_main_n_s6 : Nat.Prime 1141611418225278040694398164613143515270003954665870563942053 := by
  exact ecpp_step_of_check
    1141611418225278040694398164613143515270003954665870563942053
    1073047761772140369354172541879860147097743122270715869438362
    1050193209621094478907430667635432357706989511472330971270465
    67993878543892915391935120216778283345124156175722228224782
    698292830665798915073373441803051990740975031452538184834212
    36484525
    31290291383135124842502353110384119057738748209651839
    26 175 (by decide) ecpp_main_n_s7

private theorem ecpp_main_n_s5 : Nat.Prime 66974823252419796728961825291169710578366489223033671422909306864153986325849 := by
  exact ecpp_step_of_check
    66974823252419796728961825291169710578366489223033671422909306864153986325849
    35334099400333761027599349003824166458644311208674551002023781945922424998225
    13542377010241659529535199960421615242714488379156578797506942434866500125537
    50005757555228091531820759673735516909073328922677281348430253204677792428737
    4945268100852863698006037430195731210348708594911847141544715503231375876739
    58666917817392948
    1141611418225278040694398164613143515270003954665870563942053
    56 200 (by decide) ecpp_main_n_s6

private theorem ecpp_main_n_s4 : Nat.Prime 8893371522606891530412153897107940048251492891522997796426892081250418461312960036899 := by
  exact ecpp_step_of_check
    8893371522606891530412153897107940048251492891522997796426892081250418461312960036899
    3448450182235325287302671919286752263607721733447693023104305092729754097243800830619
    1633476402111469872932844593346356335393131347422591431996776096556199309220747761859
    200817848284858094974157570244474982647487485472564411384544231361631030619727953970
    4523816618250370538689957186636812750235429486513182246665520446027300012967691599012
    132786786
    66974823252419796728961825291169710578366489223033671422909306864153986325849
    27 256 (by decide) ecpp_main_n_s5

private theorem ecpp_main_n_s3 : Nat.Prime 112224471313238387449357709868624970707164097947053895445653277164172555812120554282037807066422889 := by
  exact ecpp_step_of_check
    112224471313238387449357709868624970707164097947053895445653277164172555812120554282037807066422889
    19467510329847475373868174160883923490018261888774655332409241957050341314347443089741252246216181
    38935020659694950747736348321767846980036523777549310664818483914100682628694886179482504492432362
    16709020522471762112733627376432080737140822543107861607329766128490549573301184408704378013790296
    75264473684566549450245349484006865370383521859977063989934670972193541672734166844865783614084118
    12618889363608
    8893371522606891530412153897107940048251492891522997796426892081250418461312960036899
    44 283 (by decide) ecpp_main_n_s4

private theorem ecpp_main_n_s2 : Nat.Prime 3822814390814152430074921028964841002168837832468447640813336458180741111226484378284169927036886459217 := by
  exact ecpp_step_of_check
    3822814390814152430074921028964841002168837832468447640813336458180741111226484378284169927036886459217
    1
    0
    2913641633909710344045282947294692618556916575002938499267153838285956925893344333917612217721400535283
    3104896071767662165984285961191714337384630381077249511122655936469922514493365779300077091712690117019
    34064
    112224471313238387449357709868624970707164097947053895445653277164172555812120554282037807066422889
    16 326 (by decide) ecpp_main_n_s3

private theorem ecpp_main_n_s1 : Nat.Prime 3130884986076790840231360322722204780776278184791658525226463131288350876856211344351096275013985327864083 := by
  exact ecpp_step_of_check
    3130884986076790840231360322722204780776278184791658525226463131288350876856211344351096275013985327864083
    3046764859368475868882666203100565970801748776793735386100933438180775075096517275396558270957467826759953
    1975096488440107265022648055652618107218146245863874831316935830048799515557882137628013511267300217103882
    1941934939709904425018335360395862880397516930529834020565836076278696665737548408202619852271452806452239
    478735888275094319505922190759504337024405014859784509013261248257777791886506320344185519995248897991530
    819
    3822814390814152430074921028964841002168837832468447640813336458180741111226484378284169927036886459217
    10 341 (by decide) ecpp_main_n_s2

/-- **Unconditional 10-Step ECPP Primality of `roasbeefMain384k1.n` (384-bit group order).** -/
theorem roasbeefMain384k1_n_prime : Nat.Prime roasbeefMain384k1.n := by
  exact ecpp_step_of_check
    roasbeefMain384k1.n
    0
    1
    30856702081909627983637844656612143088137763362949635541574240287226481232373385958240344131897700005110354164015740
    19541714282311479676630665202524127853613031680077578577975470083978557127825728145600930410169312291385041846180404
    12584942076
    3130884986076790840231360322722204780776278184791658525226463131288350876856211344351096275013985327864083
    34 351 (by decide) ecpp_main_n_s1

/-- **Unconditional 1-Step Literal-Curve ECPP Primality of `roasbeefMain384k1.p` (`2^384 - 225114369`):**
Proved directly on `y² = x³ + 7` (`s = 1, q = n, G_x = 1`) from `roasbeefMain384k1_n_prime`! -/
theorem roasbeefMain384k1_p_prime : Nat.Prime roasbeefMain384k1.p := by
  exact ecpp_step_of_check
    roasbeefMain384k1.p
    0
    7
    1
    17975744290029213815715105434958535767101911572365327988921988694619131859710015433378175485883633793802613942059109
    1
    roasbeefMain384k1.n
    1 384 (by decide) roasbeefMain384k1_n_prime

/-- **Unconditional 1-Step Shared-Tail ECPP Primality of `qTwRoasbeefMain` (383-bit quadratic-twist prime):**
Links directly in 1 `D = -3` CM-ECPP step into `ecpp_main_n_s1` (351-bit shared subchain prime)! -/
theorem qTwRoasbeefMain_prime : Nat.Prime qTwRoasbeefMain := by
  exact ecpp_step_of_check
    qTwRoasbeefMain
    0
    8
    7187699546284927131876648957230427631698361521829647232169774476328357400990265415677900971190254098361523493372618
    12860401812480733155775947518712371072406267907725738769421741530449714294311715276329115521888595869919051948130131
    4194980692
    3130884986076790840231360322722204780776278184791658525226463131288350876856211344351096275013985327864083
    32 351 (by decide) ecpp_main_n_s1

/-! ### 2D. `Roasbeef Smallest-c`: `n`, `p`, & `qTwRoasbeefSmallC` -/

private theorem ecpp_smallc_n_s7 : Nat.Prime 112047210124558404989 := by
  exact ecpp_step_of_check
    112047210124558404989
    103515663337138244824
    63322744366478723106
    37691586993009202699
    111324028241053286965
    975748
    114832118647891
    20 47 (by decide) pock_prime_114832118647891

private theorem ecpp_smallc_n_s6 : Nat.Prime 80881553642021029787339757652612667 := by
  exact ecpp_step_of_check
    80881553642021029787339757652612667
    34689588282964224708781988203085198
    50086910069316493068301244686261021
    7444009770560700066748229954923181
    69230796152067262769025446823083806
    721852454444053
    112047210124558404989
    50 67 (by decide) ecpp_smallc_n_s7

private theorem ecpp_smallc_n_s5 : Nat.Prime 10605357773438872090582637118501732541162318325707 := by
  exact ecpp_step_of_check
    10605357773438872090582637118501732541162318325707
    8829630471461447496851487708456541516531865566253
    2351301056494674301040112766137116830633804268933
    5323324344318081994277656869228587603309750433998
    112014999122883151595744647198990412157041019347
    131122082797492
    80881553642021029787339757652612667
    47 116 (by decide) ecpp_smallc_n_s6

private theorem ecpp_smallc_n_s4 : Nat.Prime 4887611063838272050053304384239232382612435363922341302488943 := by
  exact ecpp_step_of_check
    4887611063838272050053304384239232382612435363922341302488943
    0
    9
    1461615746040529469279254292311585836558175682950606381179492
    818958389825273288174949260841595001693079863993525001085187
    460862440311
    10605357773438872090582637118501732541162318325707
    39 163 (by decide) ecpp_smallc_n_s5

private theorem ecpp_smallc_n_s3 : Nat.Prime 2034636727904383161220414788940836787700246065077152191162039200946211 := by
  exact ecpp_step_of_check
    2034636727904383161220414788940836787700246065077152191162039200946211
    1615629906387896090913427698825005835131178693604862964410673057523148
    1755298846893391781015756728863616152654201150762292706661128438664169
    451542190771402052301065104280546457230338798371342058204908251250462
    1581738592750120691538538622866929404112128235246613462768855952694534
    416284500
    4887611063838272050053304384239232382612435363922341302488943
    29 202 (by decide) ecpp_smallc_n_s4

private theorem ecpp_smallc_n_s2 : Nat.Prime 658486040886834654411782070618127434002096015911511222255860202253097394565346838243 := by
  exact ecpp_step_of_check
    658486040886834654411782070618127434002096015911511222255860202253097394565346838243
    134384906303435643757506545024107639592264493043165555562420449439407631543948334320
    618170568995803961284530107110895142124416667998561555587134067421275105102162337922
    260676812158862376237709742885156184468226833027474820070617635169408771095592896643
    319968998584013893246933840015806658140753464395241647652284474380724579183410746927
    323638137391266
    2034636727904383161220414788940836787700246065077152191162039200946211
    49 231 (by decide) ecpp_smallc_n_s3

private theorem ecpp_smallc_n_s1 : Nat.Prime 57334393433246021536861324403791557342727456641603598583054293140969718204111014202810245131341 := by
  exact ecpp_step_of_check
    57334393433246021536861324403791557342727456641603598583054293140969718204111014202810245131341
    40212733715418244496092007380182977392337138103113600774746595310857383854533533922009092862799
    53616978287224325994789343173577303189782850804151467699662127081143178472711378562678790483732
    34595989381796710918712792933865435669751664604227967498118130955667545147527300371347378713649
    21039940528985884399296819919086561555841970461329207110461361875150646803637869917946350963837
    87070021038
    658486040886834654411782070618127434002096015911511222255860202253097394565346838243
    37 279 (by decide) ecpp_smallc_n_s2

/-- **Unconditional 8-Step ECPP Primality of `roasbeefSmallC384k1.n` (384-bit group order).** -/
theorem roasbeefSmallC384k1_n_prime : Nat.Prime roasbeefSmallC384k1.n := by
  exact ecpp_step_of_check
    roasbeefSmallC384k1.n
    26631941157507310500900440949579954156202767861139604621312417177399260550069712143377659248667242502051265352196705
    17754627438338207000600293966386636104135178574093069747541611451599507033379808095585106165778161668034176901464470
    16536213574456144665829602688547375262202044252481997210405891386875482306457813493351501382954826497789746362350359
    2308715199410404179841299714386557928108060212729328774480983944289430098642747899063757955808190652837391301185964
    687231587132249367544
    57334393433246021536861324403791557342727456641603598583054293140969718204111014202810245131341
    70 315 (by decide) ecpp_smallc_n_s1

/-- **Unconditional 1-Step Literal-Curve ECPP Primality of `roasbeefSmallC384k1.p` (`2^384 - 464289`):**
Proved directly on `y² = x³ + 7` (`s = 1, q = n, G_x = 1`) from `roasbeefSmallC384k1_n_prime`! -/
theorem roasbeefSmallC384k1_p_prime : Nat.Prime roasbeefSmallC384k1.p := by
  exact ecpp_step_of_check
    roasbeefSmallC384k1.p
    0
    7
    1
    20924534958079118229131144727685246713555654155708200500522120923988119801041094985296381470855521303356327350358634
    1
    roasbeefSmallC384k1.n
    1 384 (by decide) roasbeefSmallC384k1_n_prime

private theorem ecpp_qtw_smallc_s8 : Nat.Prime 2489910093087834997 := by
  exact ecpp_step_of_check
    2489910093087834997
    0
    2
    1171489397680742128
    22597235526277438
    285651163
    8716611073
    29 34 (by decide) pock_prime_8716611073

private theorem ecpp_qtw_smallc_s7 : Nat.Prime 416042387887809257232262695845473 := by
  exact ecpp_step_of_check
    416042387887809257232262695845473
    0
    7
    136052203860523545751305291195807
    1993319284445398738308167666512
    167091329539477
    2489910093087834997
    48 62 (by decide) ecpp_qtw_smallc_s8

private theorem ecpp_qtw_smallc_s6 : Nat.Prime 1994246921951294445564733532271520512003415930297 := by
  exact ecpp_step_of_check
    1994246921951294445564733532271520512003415930297
    0
    15
    812085879628346441238281410683656514949235749450
    1711568847685919669096741779658465218178621115366
    4793374377249913
    416042387887809257232262695845473
    53 109 (by decide) ecpp_qtw_smallc_s7

private theorem ecpp_qtw_smallc_s5 : Nat.Prime 35714149581521510477940001815705071433276242874941146750087326569 := by
  exact ecpp_step_of_check
    35714149581521510477940001815705071433276242874941146750087326569
    5633470061343648982811405805862901347795903252166722294570134878
    15660363234736269481187604475810291376289349793091530446409198775
    14255892575692675466318464826850895992395766541214790714445544855
    20918545642518972780073289615708894125621681487215309588703520702
    17908589547465155
    1994246921951294445564733532271520512003415930297
    54 161 (by decide) ecpp_qtw_smallc_s6

private theorem ecpp_qtw_smallc_s4 : Nat.Prime 586972825071799563749687458992544575715344470987944230263945138557511034774529 := by
  exact ecpp_step_of_check
    586972825071799563749687458992544575715344470987944230263945138557511034774529
    1
    0
    257721188498052824028342864833027815791521826244846169695978821664324093824398
    515881964517636254504800492744625742743234782702520647538843079187263802713813
    16435301748736
    35714149581521510477940001815705071433276242874941146750087326569
    44 215 (by decide) ecpp_qtw_smallc_s5

private theorem ecpp_qtw_smallc_s3 : Nat.Prime 114562553202274121009747093488548160887771894881176641043120826868682763828519086516321 := by
  exact ecpp_step_of_check
    114562553202274121009747093488548160887771894881176641043120826868682763828519086516321
    0
    13
    54629529695661813291014346643993832733660964794712300598391092169927416622722640361238
    65905760304717867773691050342819795910285755764675075388362521406377403612901156017623
    195175225
    586972825071799563749687458992544575715344470987944230263945138557511034774529
    28 259 (by decide) ecpp_qtw_smallc_s4

private theorem ecpp_qtw_smallc_s2 : Nat.Prime 2229323130286461121341912980914793623905943922051241327194569555471873512010390183659261856861 := by
  exact ecpp_step_of_check
    2229323130286461121341912980914793623905943922051241327194569555471873512010390183659261856861
    1531902580773763951507633878159011012337501388041499677708905682326989550387322682865395713119
    556321354174044521115569850268818933846039236021172018815494539454737059176170121381019712918
    105911423526741899893007480019945048468025772683952328090947660407488597879917503583230836712
    273893721133505004148016039731822364138968695900176629330053422864449426654883322009205511422
    19459440
    114562553202274121009747093488548160887771894881176641043120826868682763828519086516321
    25 286 (by decide) ecpp_qtw_smallc_s3

private theorem ecpp_qtw_smallc_s1 : Nat.Prime 94159921053909258382118378574898138292915353435658916882813552491065555024192234620970356799911539 := by
  exact ecpp_step_of_check
    94159921053909258382118378574898138292915353435658916882813552491065555024192234620970356799911539
    91135015376969831283798030399457340280000344416410671493685971802143943433888691179194349698608909
    60756676917979887522532020266304893520000229610940447662457314534762628955925794119462899799072606
    5901560483112469285252352957413260134507692896285152298442225018136180559510127686764695171753219
    3593927214329930637706623236365654119372811638264798278504370601174282222992340253864396440131563
    42237
    2229323130286461121341912980914793623905943922051241327194569555471873512010390183659261856861
    16 311 (by decide) ecpp_qtw_smallc_s2

/-- **Unconditional 9-Step ECPP Primality of `qTwRoasbeefSmallC` (381-bit quadratic-twist prime of `roasbeefSmallC384k1`).** -/
theorem qTwRoasbeefSmallC_prime : Nat.Prime qTwRoasbeefSmallC := by
  exact ecpp_step_of_check
    qTwRoasbeefSmallC
    3503244858346832247407686503747490491433330977097985980644014048009657700097806909613703796860081122616800887151565
    876163009401796342261456183974489445952600678418455591986749120508148558713091986213325328052763173601365314809559
    3877563769567877832816672439835218454346226974461244496415934543748734900706948076659050554034456440741462901157806
    589002572060337945749789333488780106423884370658986918945261198362787536279213808637471406737990175016110780749378
    46495373397581168
    94159921053909258382118378574898138292915353435658916882813552491065555024192234620970356799911539
    56 326 (by decide) ecpp_qtw_smallc_s1

/-! ### 2E. `Roasbeef Lean-Certified`: `q333_leanCert`, `n`, `p`, & `qTwRoasbeefLeanCert` -/

private theorem ecpp_q333_s7 : Nat.Prime 117000700772313555403 := by
  exact ecpp_step_of_check
    117000700772313555403
    0
    8
    73256355646297412885
    4649019984858005444
    28995148
    4035182051389
    25 42 (by decide) pock_prime_4035182051389

private theorem ecpp_q333_s6 : Nat.Prime 1805486017906319822469483931 := by
  exact ecpp_step_of_check
    1805486017906319822469483931
    0
    1
    1525205714169296891402985873
    60430478185597199781803938
    15431412
    117000700772313555403
    24 67 (by decide) ecpp_q333_s7

private theorem ecpp_q333_s5 : Nat.Prime 16341890574170269053608187495932420671 := by
  exact ecpp_step_of_check
    16341890574170269053608187495932420671
    0
    81
    1986109034725829409288612070431300989
    13288153589193901868328630356686224633
    9051241833
    1805486017906319822469483931
    34 91 (by decide) ecpp_q333_s6

private theorem ecpp_q333_s4 : Nat.Prime 5351714203332145776055928709034186159480398448240958166121 := by
  exact ecpp_step_of_check
    5351714203332145776055928709034186159480398448240958166121
    0
    1
    2068647837977743624506116118388596836596842651840132280639
    1086010240335981799889148482684523865237527557339630863997
    327484398395800035264
    16341890574170269053608187495932420671
    69 124 (by decide) ecpp_q333_s5

private theorem ecpp_q333_s3 : Nat.Prime 191511548181072896073925405331646081193655913827157248395951699725070364479 := by
  exact ecpp_step_of_check
    191511548181072896073925405331646081193655913827157248395951699725070364479
    0
    27
    55614251206506901276215376088342648958547133909547594628322640572607454966
    130113867235976760898511779969785280737528872893293299042785197188641961292
    35785085097001588
    5351714203332145776055928709034186159480398448240958166121
    55 192 (by decide) ecpp_q333_s4

private theorem ecpp_q333_s2 : Nat.Prime 32312970583983970944344879278672724756221759342089728373082129402882805286512359139 := by
  exact ecpp_step_of_check
    32312970583983970944344879278672724756221759342089728373082129402882805286512359139
    23440392390236980777808623001782996993845469207341528374536387006543927397080394095
    9711876130993327074181577816595512820979452715062218917327096406803366338432286034
    11626757426094605916463050650164585833108943629984008538583648434521718420037490784
    24963069635517379710728848896018603920515620842941007797172515147381394792048897312
    168725964
    191511548181072896073925405331646081193655913827157248395951699725070364479
    28 247 (by decide) ecpp_q333_s3

private theorem ecpp_q333_s1 : Nat.Prime 1082355262681127090751776076318421588434404002964765512697516764242885278289923334095387 := by
  exact ecpp_step_of_check
    1082355262681127090751776076318421588434404002964765512697516764242885278289923334095387
    893372597768549344747497713786633692041095367526473121591601138740159277318666878935873
    595581731845699563164998475857755794694063578350982081061067425826772851545777919290582
    144359168503719104708980691153675566625652334548960176623682347554665336389544003751094
    590698453179072995664786272743043365767008219772741459120326398366627397660429987518518
    33496
    32312970583983970944344879278672724756221759342089728373082129402882805286512359139
    16 275 (by decide) ecpp_q333_s2

/-- **Unconditional 8-Step ECPP Primality of `q333_leanCert` (333-bit prime factor of `roasbeefLeanCert384k1.n - 1`).** -/
theorem q333_leanCert_prime : Nat.Prime q333_leanCert := by
  exact ecpp_step_of_check
    q333_leanCert
    9445861183501046343137469448868543078730200190735740847442117569218155328678559893741589574351247842
    9388760029059855402151366070712414896632413709041006911497044001439000612832385886891228203742909599
    6947489894760543183110787392833483804985503122593069431646153579887326977976888928051850864141046303
    1900892056743212841623318312061530929613789835328286349447173240809891241120017861332548607397532192
    8885404800455
    1082355262681127090751776076318421588434404002964765512697516764242885278289923334095387
    44 290 (by decide) ecpp_q333_s1

/-- **Unconditional 1-Step Pocklington Primality of `roasbeefLeanCert384k1.n` (384-bit group order):**
Discharged directly from `q333_leanCert_prime` (`q333_leanCert ∣ n - 1` and `q333_leanCert² > n`)! -/
theorem roasbeefLeanCert384k1_n_prime : Nat.Prime roasbeefLeanCert384k1.n := by
  apply pocklington_single 384 roasbeefLeanCert384k1.n 2 q333_leanCert 1
    (by decide) (by decide) q333_leanCert_prime
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Unconditional 1-Step Literal-Curve ECPP Primality of `roasbeefLeanCert384k1.p` (`2^384 - 2^192 - 7036553`):**
Proved directly on `y² = x³ + 7` (`s = 1, q = n, G_x = 1`) from `roasbeefLeanCert384k1_n_prime`! -/
theorem roasbeefLeanCert384k1_p_prime : Nat.Prime roasbeefLeanCert384k1.p := by
  exact ecpp_step_of_check
    roasbeefLeanCert384k1.p
    0
    7
    1
    27037821426199888100854561441390860832971296556430328211659819838715460219727018472406154129671943173703436054020994
    1
    roasbeefLeanCert384k1.n
    1 384 (by decide) roasbeefLeanCert384k1_n_prime

private theorem ecpp_qtw_leancert_s8 : Nat.Prime 21098218482305283211159 := by
  exact ecpp_step_of_check
    21098218482305283211159
    6697847137239772447985
    18530710413030037106096
    15689121827003277234881
    10652094800458960512655
    46491256
    453810464543809
    26 49 (by decide) pock_prime_453810464543809

private theorem ecpp_qtw_leancert_s7 : Nat.Prime 209413618335599203616775185309346166033 := by
  exact ecpp_step_of_check
    209413618335599203616775185309346166033
    0
    1
    131721469018494813293676941651363416904
    201419073067674234899197656234318793240
    9925654078861248
    21098218482305283211159
    54 75 (by decide) ecpp_qtw_leancert_s8

private theorem ecpp_qtw_leancert_s6 : Nat.Prime 20163315690195041846924539661283005842191223673 := by
  exact ecpp_step_of_check
    20163315690195041846924539661283005842191223673
    3180005767536917782062030288628404960582050510
    8841109075089625803682866746179938587785108231
    14134230957405155125314626141664822347151699476
    18963878143406235252515621056358184835800473404
    96284644
    209413618335599203616775185309346166033
    27 128 (by decide) ecpp_qtw_leancert_s7

private theorem ecpp_qtw_leancert_s5 : Nat.Prime 5021821055017961362334266291240756575372893704439777973839 := by
  exact ecpp_step_of_check
    5021821055017961362334266291240756575372893704439777973839
    4384129492475998014736264222511771613420780218161710929540
    4596693346656652463935598245421433267404818046921066610973
    4155405152036976152596968217339747418542807884948304110221
    4560095683289688434009587929217262522930026038090140423540
    249057304472
    20163315690195041846924539661283005842191223673
    38 154 (by decide) ecpp_qtw_leancert_s6

private theorem ecpp_qtw_leancert_s4 : Nat.Prime 34366239920247684787329763157064613344100646006039200844113921401441341 := by
  exact ecpp_step_of_check
    34366239920247684787329763157064613344100646006039200844113921401441341
    10364421563249301761258182539432184976792258319281663746637531851228333
    25274642057748297277454164438264451083756559761055285276888016268784891
    21990960452766690523038878981241692858028967203748798081920173719871138
    3277066218977261885877192182806014654969148716313741373335529734273634
    6843382020932
    5021821055017961362334266291240756575372893704439777973839
    43 192 (by decide) ecpp_qtw_leancert_s5

private theorem ecpp_qtw_leancert_s3 : Nat.Prime 10554859106087373910457638439683597868351119774368633390522287220147659793842701 := by
  exact ecpp_step_of_check
    10554859106087373910457638439683597868351119774368633390522287220147659793842701
    1718991041645463263978873459258947681346004269250729938737793770603418039029957
    9328560792918866958943590238800995487362085541913395511998583174236330581268410
    6274582563198427532606255870921416163615113737310757337363877975879107124179202
    9237849014956808295270378320651042713209822098189561755911251897814098715241197
    307128715
    34366239920247684787329763157064613344100646006039200844113921401441341
    29 235 (by decide) ecpp_qtw_leancert_s4

private theorem ecpp_qtw_leancert_s2 : Nat.Prime 1020021320140806162522278417370061905907505456962972318462073344599836071888891168122751 := by
  exact ecpp_step_of_check
    1020021320140806162522278417370061905907505456962972318462073344599836071888891168122751
    373561568405909935662142219645816696383161358583428614672857979215584704777097807962413
    747123136811819871324284439291633392766322717166857229345715958431169409554195615924826
    862228084224589781894265982877347659566207515223738951207557917630182120220293182768376
    458906734344879982609916719802658999868211748178539190202077879708167138061038346802299
    96639975
    10554859106087373910457638439683597868351119774368633390522287220147659793842701
    27 263 (by decide) ecpp_qtw_leancert_s3

private theorem ecpp_qtw_leancert_s1 : Nat.Prime 2837870291775908454862644393827279172927025457734615617674398182141802657845397151598450173023085469289 := by
  exact ecpp_step_of_check
    2837870291775908454862644393827279172927025457734615617674398182141802657845397151598450173023085469289
    0
    2197
    660988452026900012604928867907037305765229069730284995447639259509828622586715832367298074464472976824
    2468292728483863763702563379448152270647980719426930461422798977462187335344048614200147650699486333380
    2782167623108272
    1020021320140806162522278417370061905907505456962972318462073344599836071888891168122751
    52 290 (by decide) ecpp_qtw_leancert_s2

/-- **Unconditional 9-Step ECPP Primality of `qTwRoasbeefLeanCert` (367-bit quadratic-twist prime of `roasbeefLeanCert384k1`).** -/
theorem qTwRoasbeefLeanCert_prime : Nat.Prime qTwRoasbeefLeanCert := by
  exact ecpp_step_of_check
    qTwRoasbeefLeanCert
    37483694818898306068559411233327654636491118997625613330716440010168976812085054318992481052680635553694707753
    106908196707255647740190823842224411232544140498612396150711853567669034698009131526761864750713798332057477103
    222635093765412589834097811497636209095841853946870257677269578649823387157217265029696514398533747962730423695
    19357664862462544500953236029610368216042556291569808614660432422681748268130630036945034596544682917208484783
    86599166
    2837870291775908454862644393827279172927025457734615617674398182141802657845397151598450173023085469289
    27 341 (by decide) ecpp_qtw_leancert_s1

/-! ### 2F. Automatic `Fact` Instances, Zero-Hypothesis `PrimeOrderJ0Curve`s, & 18-Prime Master Bundle -/

instance instFactCallebtc384k1P : Fact callebtc384k1.p.Prime := ⟨callebtc384k1_p_prime⟩
instance instFactCallebtc384k1N : Fact callebtc384k1.n.Prime := ⟨callebtc384k1_n_prime⟩
instance instFactRoasbeefMain384k1P : Fact roasbeefMain384k1.p.Prime := ⟨roasbeefMain384k1_p_prime⟩
instance instFactRoasbeefMain384k1N : Fact roasbeefMain384k1.n.Prime := ⟨roasbeefMain384k1_n_prime⟩
instance instFactRoasbeefSmallC384k1P : Fact roasbeefSmallC384k1.p.Prime := ⟨roasbeefSmallC384k1_p_prime⟩
instance instFactRoasbeefSmallC384k1N : Fact roasbeefSmallC384k1.n.Prime := ⟨roasbeefSmallC384k1_n_prime⟩
instance instFactRoasbeefTwistOptB11P : Fact roasbeefTwistOptB11.p.Prime := ⟨roasbeefTwistOptB11_p_prime⟩
instance instFactRoasbeefTwistOptB11N : Fact roasbeefTwistOptB11.n.Prime := ⟨roasbeefTwistOptB11_n_prime⟩
instance instFactRoasbeefLeanCert384k1P : Fact roasbeefLeanCert384k1.p.Prime := ⟨roasbeefLeanCert384k1_p_prime⟩
instance instFactRoasbeefLeanCert384k1N : Fact roasbeefLeanCert384k1.n.Prime := ⟨roasbeefLeanCert384k1_n_prime⟩
instance instFactQ373TwistOpt : Fact q373_twistOpt.Prime := ⟨q373_twistOpt_prime⟩
instance instFactQTwRoasbeefTwistOpt : Fact qTwRoasbeefTwistOpt.Prime := ⟨qTwRoasbeefTwistOpt_prime⟩

/-- Zero-hypothesis `PrimeOrderJ0Curve` for `callebtc/secp384k1`. -/
def callebtc384k1Unconditional : PrimeOrderJ0Curve :=
  callebtc384k1PrimeCurve callebtc384k1_p_prime callebtc384k1_n_prime

/-- Zero-hypothesis `PrimeOrderJ0Curve` for `Roasbeef/secp384k1 (Main)`. -/
def roasbeefMain384k1Unconditional : PrimeOrderJ0Curve :=
  roasbeefMain384k1PrimeCurve roasbeefMain384k1_p_prime roasbeefMain384k1_n_prime

/-- Zero-hypothesis `PrimeOrderJ0Curve` for `Roasbeef Smallest-c`. -/
def roasbeefSmallC384k1Unconditional : PrimeOrderJ0Curve :=
  roasbeefSmallC384k1PrimeCurve roasbeefSmallC384k1_p_prime roasbeefSmallC384k1_n_prime

/-- Zero-hypothesis `PrimeOrderJ0Curve` for `Roasbeef Twist-Optimal b=11`. -/
def roasbeefTwistOptB11Unconditional : PrimeOrderJ0Curve :=
  roasbeefTwistOptB11PrimeCurve roasbeefTwistOptB11_p_prime roasbeefTwistOptB11_n_prime

/-- Zero-hypothesis `PrimeOrderJ0Curve` for `Roasbeef Lean-Certified`. -/
def roasbeefLeanCert384k1Unconditional : PrimeOrderJ0Curve :=
  roasbeefLeanCert384k1PrimeCurve roasbeefLeanCert384k1_p_prime roasbeefLeanCert384k1_n_prime

/-- **HEADLINE B7 — Complete 18-Prime Unconditional Certification Across All Five `secp384k1` Candidates:**
Certifies simultaneously (placeholder-free, kernel-verified, zero probable-prime caveats!) that
EVERY single prime parameter in `RhoFloor.Secp384k1CurveFloor` is unconditionally prime in Lean's
kernel: all 5 field primes `c.p`, all 5 group orders `c.n`, all 5 quadratic-twist primes `qTw*`,
`q373_twistOpt`, `q333_leanCert`, and `q_calle_E1`! -/
theorem all_secp384k1_eighteen_primes_certified :
    (∀ c ∈ allSecp384k1Candidates, Nat.Prime c.p ∧ Nat.Prime c.n) ∧
    Nat.Prime q373_twistOpt ∧
    Nat.Prime q333_leanCert ∧
    Nat.Prime qTwRoasbeefTwistOpt ∧
    Nat.Prime qTwCallebtc ∧
    Nat.Prime qTwRoasbeefMain ∧
    Nat.Prime qTwRoasbeefSmallC ∧
    Nat.Prime qTwRoasbeefLeanCert ∧
    Nat.Prime q_calle_E1 := by
  refine ⟨?_, q373_twistOpt_prime, q333_leanCert_prime, qTwRoasbeefTwistOpt_prime,
    qTwCallebtc_prime, qTwRoasbeefMain_prime, qTwRoasbeefSmallC_prime,
    qTwRoasbeefLeanCert_prime, q_calle_E1_prime⟩
  intro c hc
  simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨callebtc384k1_p_prime, callebtc384k1_n_prime⟩
  · exact ⟨roasbeefMain384k1_p_prime, roasbeefMain384k1_n_prime⟩
  · exact ⟨roasbeefSmallC384k1_p_prime, roasbeefSmallC384k1_n_prime⟩
  · exact ⟨roasbeefTwistOptB11_p_prime, roasbeefTwistOptB11_n_prime⟩
  · exact ⟨roasbeefLeanCert384k1_p_prime, roasbeefLeanCert384k1_n_prime⟩

/-! ## Section 3: Generic `j = 0` Jacobian Engine, Concrete Cofactor-1 Generators, Hasse `n < p` Closure, Exact 383-Bit MOV Orders, & Unconditional Sharp Weil Bounds -/

/-- Pure-`ℕ` Jacobian point doubling for any `j = 0` curve `y² = x³ + b (mod p)` (`a = 0`, `M = 3 X²`). -/
def j0JacDbl (p : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  if Z % p = 0 ∨ Y % p = 0 then (1, 1, 0)
  else
    let Y2 := (Y * Y) % p
    let S := (4 * X * Y2) % p
    let M := (3 * ((X * X) % p)) % p
    let X3 := ECPP.msub p (M * M) (2 * S)
    let Y3 := ECPP.msub p (M * ECPP.msub p S X3) (8 * Y2 * Y2)
    let Z3 := (2 * Y * Z) % p
    (X3, Y3, Z3)

/-- Pure-`ℕ` Jacobian point addition for any `j = 0` curve `y² = x³ + b (mod p)`. -/
def j0JacAdd (p : ℕ) (P1 P2 : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := P1
  let (X2, Y2, Z2) := P2
  if Z1 % p = 0 then P2
  else if Z2 % p = 0 then P1
  else
    let Z1_2 := (Z1 * Z1) % p
    let Z2_2 := (Z2 * Z2) % p
    let U1 := (X1 * Z2_2) % p
    let U2 := (X2 * Z1_2) % p
    let S1 := (((Y1 * Z2_2) % p) * Z2) % p
    let S2 := (((Y2 * Z1_2) % p) * Z1) % p
    if U1 = U2 then
      if S1 = S2 then j0JacDbl p P1 else (1, 1, 0)
    else
      let H := ECPP.msub p U2 U1
      let R := ECPP.msub p S2 S1
      let H2 := (H * H) % p
      let H3 := (H2 * H) % p
      let U1H2 := (U1 * H2) % p
      let X3 := ECPP.msub p (ECPP.msub p (R * R) H3) (2 * U1H2)
      let Y3 := ECPP.msub p (R * ECPP.msub p U1H2 X3) (S1 * H3)
      let Z3 := (((H * Z1) % p) * Z2) % p
      (X3, Y3, Z3)

/-- Structurally recursive binary double-and-add Jacobian scalar multiplication for `y² = x³ + b (mod p)`. -/
def j0JacSMulFuel (p : ℕ) : ℕ → ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)
  | 0, _, acc, _ => acc
  | fuel + 1, k, acc, cur =>
    if k = 0 then acc
    else
      let acc' := if k % 2 = 1 then j0JacAdd p acc cur else acc
      let cur' := j0JacDbl p cur
      j0JacSMulFuel p fuel (k / 2) acc' cur'

/-- Compute `k • P` in Jacobian coordinates for `y² = x³ + b (mod p)`. -/
def j0JacSMul (p fuel k : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  j0JacSMulFuel p fuel k (1, 1, 0) P

private lemma msub_cast_zmod_prime {p : ℕ} [Fact p.Prime] (x y : ℕ) :
    ((ECPP.msub p x y : ℕ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  unfold ECPP.msub
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hyp : y % p ≤ p := le_of_lt (Nat.mod_lt y hp)
  have hle : y % p ≤ x % p + p := le_trans hyp (Nat.le_add_left p (x % p))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private lemma j0_two_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma j0_negY {p : ℕ} (b x y : ZMod p) :
    (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.negY x y = -y := by
  change -y - 0 * x - 0 = -y; ring

private lemma j0_addX {p : ℕ} (b x₁ x₂ ℓ : ZMod p) :
    (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = ℓ ^ 2 - x₁ - x₂; ring

private lemma j0_addY {p : ℕ} (b x₁ x₂ y₁ ℓ : ZMod p) :
    (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.addY x₁ x₂ y₁ ℓ =
      -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, j0_negY, j0_addX]

private lemma jacRep_j0Dbl {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (b : ZMod p)
    {J : ℕ × ℕ × ℕ} {P : (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (h : JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) J P) :
    JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) (j0JacDbl p J) (P + P) := by
  set W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, b⟩
  have h2ne : (2 : ZMod p) ≠ 0 := j0_two_ne_zero hp5
  rcases J with ⟨X, Y, Z⟩
  rcases h with ⟨hZ0, rfl⟩ | ⟨x, y, hns, hZne, rfl, hX, hY⟩
  · have hZm : Z % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z p).mp hZ0)
    simp only [j0JacDbl, hZm, true_or, ↓reduceIte, add_zero]
    left; exact ⟨by simp, rfl⟩
  · have hZmn : Z % p ≠ 0 := fun h0 =>
      hZne ((ZMod.natCast_eq_zero_iff Z p).mpr (Nat.dvd_of_mod_eq_zero h0))
    by_cases hYm : Y % p = 0
    · have hY0 : (Y : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff Y p).mpr (Nat.dvd_of_mod_eq_zero hYm)
      have hy0 : y = 0 := by
        rw [hY0] at hY
        exact (mul_eq_zero.mp hY.symm).resolve_right (pow_ne_zero 3 hZne)
      simp only [j0JacDbl, hYm, or_true, ↓reduceIte]
      left
      refine ⟨by simp, ?_⟩
      apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      rw [j0_negY, hy0, neg_zero]
    · have hYne : (Y : ZMod p) ≠ 0 := fun h0 =>
        hYm (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Y p).mp h0))
      have hyne : y ≠ 0 := fun hy0 => hYne (by rw [hy0, zero_mul] at hY; exact hY)
      have hyneg : y ≠ W.toAffine.negY x y := by
        rw [j0_negY]
        intro heq
        have h2y : (2 : ZMod p) * y = 0 := by linear_combination heq
        exact (mul_eq_zero.mp h2y).elim h2ne hyne
      have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns) (h₂ := hns)
      rw [hadd]
      have hsl : W.toAffine.slope x x y y = (3 * x ^ 2) / (2 * y) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, j0_negY]
        change (3 * x ^ 2 + 2 * 0 * x + 0 - 0 * y) / (y - -y) = _
        ring
      simp only [j0JacDbl, hZmn, hYm, or_self, ↓reduceIte]
      set Y2 := (Y * Y) % p
      set S := (4 * X * Y2) % p
      set M := (3 * ((X * X) % p)) % p
      set X3 := ECPP.msub p (M * M) (2 * S)
      have hY2c : (Y2 : ZMod p) = y ^ 2 * (Z : ZMod p) ^ 6 := by
        simp only [Y2, ZMod.natCast_mod, Nat.cast_mul, hY]; ring
      have hSc : (S : ZMod p) = 4 * x * y ^ 2 * (Z : ZMod p) ^ 8 := by
        simp only [S, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX, hY2c]; ring
      have hMc : (M : ZMod p) = 3 * x ^ 2 * (Z : ZMod p) ^ 4 := by
        simp only [M, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX]; ring
      have hX3c : (X3 : ZMod p) = ((3 * x ^ 2) ^ 2 - 8 * x * y ^ 2) * (Z : ZMod p) ^ 8 := by
        simp only [X3, msub_cast_zmod_prime, Nat.cast_mul, Nat.cast_ofNat, hMc, hSc]; ring
      right
      refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
      · simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_ne_zero (mul_ne_zero h2ne hYne) hZne
      · rw [j0_addX, hsl]
        simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, hX3c, hY]
        field_simp [h2ne, hyne, hZne]
        ring
      · rw [j0_addY, hsl]
        simp only [msub_cast_zmod_prime, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
          hMc, hSc, hX3c, hY2c, hY]
        field_simp [h2ne, hyne, hZne]
        ring

private lemma jacRep_j0Add {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (b : ZMod p)
    {J1 J2 : ℕ × ℕ × ℕ} {P1 P2 : (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (h1 : JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) J1 P1)
    (h2 : JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) J2 P2) :
    JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) (j0JacAdd p J1 J2) (P1 + P2) := by
  set W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, b⟩
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rcases J1 with ⟨X1, Y1, Z1⟩
  rcases J2 with ⟨X2, Y2, Z2⟩
  rcases h1 with ⟨hZ1_0, rfl⟩ | ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
  · have hZ1m : Z1 % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z1 p).mp hZ1_0)
    simp only [j0JacAdd, hZ1m, ↓reduceIte, zero_add]
    exact h2
  · have hZ1mn : Z1 % p ≠ 0 := fun h0 =>
      hZ1ne ((ZMod.natCast_eq_zero_iff Z1 p).mpr (Nat.dvd_of_mod_eq_zero h0))
    rcases h2 with ⟨hZ2_0, rfl⟩ | ⟨x2, y2, hns2, hZ2ne, rfl, hX2, hY2⟩
    · have hZ2m : Z2 % p = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff Z2 p).mp hZ2_0)
      simp only [j0JacAdd, hZ1mn, hZ2m, ↓reduceIte, add_zero]
      right; exact ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩
    · have hZ2mn : Z2 % p ≠ 0 := fun h0 =>
        hZ2ne ((ZMod.natCast_eq_zero_iff Z2 p).mpr (Nat.dvd_of_mod_eq_zero h0))
      simp only [j0JacAdd, hZ1mn, hZ2mn, ↓reduceIte]
      set Z1_2 := (Z1 * Z1) % p
      set Z2_2 := (Z2 * Z2) % p
      set U1 := (X1 * Z2_2) % p
      set U2 := (X2 * Z1_2) % p
      set S1 := (((Y1 * Z2_2) % p) * Z2) % p
      set S2 := (((Y2 * Z1_2) % p) * Z1) % p
      have hU1c : (U1 : ZMod p) = x1 * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
        simp only [U1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hX1]; ring
      have hU2c : (U2 : ZMod p) = x2 * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
        simp only [U2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hX2]; ring
      have hS1c : (S1 : ZMod p) = y1 * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
        simp only [S1, Z2_2, ZMod.natCast_mod, Nat.cast_mul, hY1]; ring
      have hS2c : (S2 : ZMod p) = y2 * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
        simp only [S2, Z1_2, ZMod.natCast_mod, Nat.cast_mul, hY2]; ring
      have hZ12_sq : (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)
      have hZ12_cb : (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne)
      by_cases hU : U1 = U2
      · simp only [hU, ↓reduceIte]
        have hx : x1 = x2 := by
          have hc : (U1 : ZMod p) = (U2 : ZMod p) := by rw [hU]
          rw [hU1c, hU2c, mul_assoc, mul_assoc] at hc
          exact mul_right_cancel₀ hZ12_sq hc
        subst hx
        by_cases hS : S1 = S2
        · simp only [hS, ↓reduceIte]
          have hy : y1 = y2 := by
            have hc : (S1 : ZMod p) = (S2 : ZMod p) := by rw [hS]
            rw [hS1c, hS2c, mul_assoc, mul_assoc] at hc
            exact mul_right_cancel₀ hZ12_cb hc
          subst hy
          exact jacRep_j0Dbl hp5 b (Or.inr ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩)
        · simp only [hS, ↓reduceIte]
          have hy_ne : y1 ≠ y2 := by
            intro hy; subst hy
            have hc : (S1 : ZMod p) = (S2 : ZMod p) := by rw [hS1c, hS2c]
            have hval := congrArg ZMod.val hc
            rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos),
                ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos)] at hval
            exact hS hval
          have heq1 := hns1.left
          have heq2 := hns2.left
          rw [WeierstrassCurve.Affine.equation_iff] at heq1 heq2
          change y1 ^ 2 + 0 * x1 * y1 + 0 * y1 = x1 ^ 3 + 0 * x1 ^ 2 + 0 * x1 + b at heq1
          change y2 ^ 2 + 0 * x1 * y2 + 0 * y2 = x1 ^ 3 + 0 * x1 ^ 2 + 0 * x1 + b at heq2
          have hsq : y1 ^ 2 = y2 ^ 2 := by linear_combination heq1 - heq2
          have hsum : y1 + y2 = 0 :=
            (mul_eq_zero.mp (by linear_combination hsq : (y1 - y2) * (y1 + y2) = 0)).resolve_left
              (sub_ne_zero.mpr hy_ne)
          have hy_neg : y1 = W.toAffine.negY x1 y2 := by rw [j0_negY]; linear_combination hsum
          left
          refine ⟨by simp, ?_⟩
          exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy_neg
      · simp only [hU, ↓reduceIte]
        have hx_ne : x1 ≠ x2 := by
          intro hx; subst hx
          have hc : (U1 : ZMod p) = (U2 : ZMod p) := by rw [hU1c, hU2c]
          have hval := congrArg ZMod.val hc
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos),
              ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos)] at hval
          exact hU hval
        have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne (h₁ := hns1) (h₂ := hns2)
        rw [hadd]
        have hsl : W.toAffine.slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) :=
          WeierstrassCurve.Affine.slope_of_X_ne hx_ne
        set H := ECPP.msub p U2 U1
        set R := ECPP.msub p S2 S1
        have hH_cast : (H : ZMod p) = (x2 - x1) * (Z1 : ZMod p) ^ 2 * (Z2 : ZMod p) ^ 2 := by
          rw [msub_cast_zmod_prime, hU2c, hU1c]; ring
        have hR_cast : (R : ZMod p) = (y2 - y1) * (Z1 : ZMod p) ^ 3 * (Z2 : ZMod p) ^ 3 := by
          rw [msub_cast_zmod_prime, hS2c, hS1c]; ring
        have hxsub_ne : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx_ne
        have hxsub_ne' : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx_ne.symm
        have hH_ne : (H : ZMod p) ≠ 0 := by
          rw [hH_cast, mul_assoc]; exact mul_ne_zero hxsub_ne' hZ12_sq
        right
        refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
        · simp only [ZMod.natCast_mod, Nat.cast_mul]
          exact mul_ne_zero (mul_ne_zero hH_ne hZ1ne) hZ2ne
        · rw [j0_addX, hsl]
          simp only [msub_cast_zmod_prime, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
            hH_cast, hR_cast, hU1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]
          ring
        · rw [j0_addY, hsl]
          simp only [msub_cast_zmod_prime, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
            hH_cast, hR_cast, hU1c, hS1c]
          field_simp [hxsub_ne, hZ1ne, hZ2ne]
          ring

private lemma jacRep_j0SMulFuel {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (b : ZMod p) :
    ∀ (fuel k : ℕ), k < 2 ^ fuel →
      ∀ (Jacc Jcur : ℕ × ℕ × ℕ) (A C : (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point),
        JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) Jacc A →
        JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) Jcur C →
        JacRep (⟨0, 0, 0, 0, b⟩ : WeierstrassCurve (ZMod p)) (j0JacSMulFuel p fuel k Jacc Jcur) (A + k • C) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk Jacc _ A _ hA _
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simpa [j0JacSMulFuel] using hA
  | succ fuel ih =>
    intro k hk Jacc Jcur A C hA hC
    unfold j0JacSMulFuel
    split_ifs with hk0 hodd
    · subst hk0; simpa using hA
    · have hlt : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
      have hres := ih (k / 2) hlt (j0JacAdd p Jacc Jcur) (j0JacDbl p Jcur) (A + C) (C + C)
        (jacRep_j0Add hp5 b hA hC) (jacRep_j0Dbl hp5 b hC)
      have heq : (A + C) + (k / 2) • (C + C) = A + k • C := by
        rw [← two_nsmul, smul_smul, add_assoc, ← succ_nsmul']; congr 2; omega
      rwa [heq] at hres
    · have hlt : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
      have hres := ih (k / 2) hlt Jacc (j0JacDbl p Jcur) A (C + C) hA (jacRep_j0Dbl hp5 b hC)
      have heq : A + (k / 2) • (C + C) = A + k • C := by
        rw [← two_nsmul, smul_smul]; congr 2; omega
      rwa [heq] at hres

theorem j0_curve_Δ_ne_zero {p b : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hb : b % p ≠ 0) :
    (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0 := by
  have hΔ : (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)).Δ =
      -((432 : ZMod p) * (b : ZMod p) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have h2ne : (2 : ZMod p) ≠ 0 := j0_two_ne_zero hp5
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h432 : (432 : ZMod p) ≠ 0 := by
    have : (432 : ZMod p) = (2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 4 h2ne) (pow_ne_zero 3 h3ne)
  have hbne : (b : ZMod p) ≠ 0 := fun h0 =>
    hb (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff b p).mp h0))
  exact neg_ne_zero.mpr (mul_ne_zero h432 (pow_ne_zero 2 hbne))

theorem j0_point_nonsingular {p b px py : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hb : b % p ≠ 0)
    (heq : (py * py) % p = (px ^ 3 + b) % p) :
    (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)).toAffine.Nonsingular
      (px : ZMod p) (py : ZMod p) := by
  refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (j0_curve_Δ_ne_zero hp5 hb)).mp ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  change (py : ZMod p) ^ 2 + 0 * (px : ZMod p) * (py : ZMod p) + 0 * (py : ZMod p) =
    (px : ZMod p) ^ 3 + 0 * (px : ZMod p) ^ 2 + 0 * (px : ZMod p) + (b : ZMod p)
  have hcast := zmod_natCast_eq_of_mod_eq heq
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at hcast
  linear_combination hcast

/-- Universal `j = 0` scalar-order certification theorem: if `(j0JacSMul p fuel n (px, py, 1)).2.2 % p = 0`,
then `n • G = 0` for the nonsingular affine point `G = .some px py hns` on `y² = x³ + b (mod p)`. -/
theorem j0_nsmul_eq_zero_of_check {p b px py fuel n : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hfuel : n < 2 ^ fuel)
    (hns : (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)).toAffine.Nonsingular
      (px : ZMod p) (py : ZMod p))
    (hZ : (j0JacSMul p fuel n (px, py, 1)).2.2 % p = 0) :
    n • (WeierstrassCurve.Affine.Point.some (px : ZMod p) (py : ZMod p) hns) = 0 := by
  let G : (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)).toAffine.Point :=
    .some (px : ZMod p) (py : ZMod p) hns
  have h0 : JacRep (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)) (1, 1, 0) 0 :=
    Or.inl ⟨by simp, rfl⟩
  have hG : JacRep (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p)) (px, py, 1) G :=
    Or.inr ⟨(px : ZMod p), (py : ZMod p), hns, by simp, rfl, by simp, by simp⟩
  have hrep : JacRep (⟨0, 0, 0, 0, (b : ZMod p)⟩ : WeierstrassCurve (ZMod p))
      (j0JacSMul p fuel n (px, py, 1)) (n • G) := by
    simpa [j0JacSMul] using jacRep_j0SMulFuel hp5 (b : ZMod p) fuel n hfuel (1, 1, 0) (px, py, 1) 0 G h0 hG
  have hZ0 : ((j0JacSMul p fuel n (px, py, 1)).2.2 : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hZ)
  rcases hrep with ⟨_, hzero⟩ | ⟨_, _, _, hne, _⟩
  · exact hzero
  · exact absurd hZ0 hne

/-! ### 3A. Concrete Kernel-Verified Base Points `G` & Cofactor-1 `n < p` Hasse Closure on ALL FIVE `secp384k1` Curves -/

/-- Concrete nonzero generator `G` on `Roasbeef Twist-Optimal b=11` (`x = 2`). -/
def G_roasbeefTwistOptB11 : roasbeefTwistOptB11.curve.toAffine.Point :=
  .some (2 : ZMod roasbeefTwistOptB11.p)
    (37397767809809652435105539740328135431233953391504884757485441989259737835337178682533918210135092104262620844329686 : ZMod roasbeefTwistOptB11.p)
    (j0_point_nonsingular (by decide) (by decide) (by decide))

/-- Concrete nonzero generator `G` on `callebtc/secp384k1` (`x = 4`). -/
def G_callebtc384k1 : callebtc384k1.curve.toAffine.Point :=
  .some (4 : ZMod callebtc384k1.p)
    (28932986600017644490200587387526711123108215001712462470246128541483392391400910083434324393245392184325488523663774 : ZMod callebtc384k1.p)
    (j0_point_nonsingular (by decide) (by decide) (by decide))

/-- Concrete nonzero generator `G` on `Roasbeef Main` (`x = 1`). -/
def G_roasbeefMain384k1 : roasbeefMain384k1.curve.toAffine.Point :=
  .some (1 : ZMod roasbeefMain384k1.p)
    (17975744290029213815715105434958535767101911572365327988921988694619131859710015433378175485883633793802613942059109 : ZMod roasbeefMain384k1.p)
    (j0_point_nonsingular (by decide) (by decide) (by decide))

/-- Concrete nonzero generator `G` on `Roasbeef Smallest-c` (`x = 1`). -/
def G_roasbeefSmallC384k1 : roasbeefSmallC384k1.curve.toAffine.Point :=
  .some (1 : ZMod roasbeefSmallC384k1.p)
    (20924534958079118229131144727685246713555654155708200500522120923988119801041094985296381470855521303356327350358634 : ZMod roasbeefSmallC384k1.p)
    (j0_point_nonsingular (by decide) (by decide) (by decide))

/-- Concrete nonzero generator `G` on `Roasbeef Lean-Certified` (`x = 1`). -/
def G_roasbeefLeanCert384k1 : roasbeefLeanCert384k1.curve.toAffine.Point :=
  .some (1 : ZMod roasbeefLeanCert384k1.p)
    (27037821426199888100854561441390860832971296556430328211659819838715460219727018472406154129671943173703436054020994 : ZMod roasbeefLeanCert384k1.p)
    (j0_point_nonsingular (by decide) (by decide) (by decide))

theorem roasbeefTwistOptB11_n_nsmul_G : roasbeefTwistOptB11.n • G_roasbeefTwistOptB11 = 0 :=
  j0_nsmul_eq_zero_of_check (fuel := 384) (by decide) (by decide) _ (by decide)

theorem callebtc384k1_n_nsmul_G : callebtc384k1.n • G_callebtc384k1 = 0 :=
  j0_nsmul_eq_zero_of_check (fuel := 384) (by decide) (by decide) _ (by decide)

theorem roasbeefMain384k1_n_nsmul_G : roasbeefMain384k1.n • G_roasbeefMain384k1 = 0 :=
  j0_nsmul_eq_zero_of_check (fuel := 384) (by decide) (by decide) _ (by decide)

theorem roasbeefSmallC384k1_n_nsmul_G : roasbeefSmallC384k1.n • G_roasbeefSmallC384k1 = 0 :=
  j0_nsmul_eq_zero_of_check (fuel := 384) (by decide) (by decide) _ (by decide)

theorem roasbeefLeanCert384k1_n_nsmul_G : roasbeefLeanCert384k1.n • G_roasbeefLeanCert384k1 = 0 :=
  j0_nsmul_eq_zero_of_check (fuel := 384) (by decide) (by decide) _ (by decide)

/-- **HEADLINE — Unconditional Hasse `n < p` Cofactor-1 Closure & Exact `ZMod n ≃ E(𝔽_p)` Bijection
Across ALL FIVE 384-Bit `secp384k1` Curves (Zero Primality Hypotheses!):**
Closes the `n < p` group-order bottleneck unconditionally on all four `n < p` curves AND on
`roasbeefLeanCert384k1`: for every one of the 5 curves, the explicit generator `G` has exact order
`c.n`, cofactor `h = 1`, `#E(𝔽_p) = c.n`, `⟨G⟩ = ⊤`, and bijection `x ↦ x.val • G : ZMod c.n ≃ E(𝔽_p)`. -/
theorem all_five_secp384k1_cofactor_one_and_bijective :
    (addOrderOf G_roasbeefTwistOptB11 = roasbeefTwistOptB11.n ∧
     (AddSubgroup.zmultiples G_roasbeefTwistOptB11).index = 1 ∧
     Fintype.card roasbeefTwistOptB11.curve.toAffine.Point = roasbeefTwistOptB11.n ∧
     AddSubgroup.zmultiples G_roasbeefTwistOptB11 = ⊤ ∧
     Function.Bijective (fun x : ZMod roasbeefTwistOptB11.n => x.val • G_roasbeefTwistOptB11)) ∧
    (addOrderOf G_callebtc384k1 = callebtc384k1.n ∧
     (AddSubgroup.zmultiples G_callebtc384k1).index = 1 ∧
     Fintype.card callebtc384k1.curve.toAffine.Point = callebtc384k1.n ∧
     AddSubgroup.zmultiples G_callebtc384k1 = ⊤ ∧
     Function.Bijective (fun x : ZMod callebtc384k1.n => x.val • G_callebtc384k1)) ∧
    (addOrderOf G_roasbeefMain384k1 = roasbeefMain384k1.n ∧
     (AddSubgroup.zmultiples G_roasbeefMain384k1).index = 1 ∧
     Fintype.card roasbeefMain384k1.curve.toAffine.Point = roasbeefMain384k1.n ∧
     AddSubgroup.zmultiples G_roasbeefMain384k1 = ⊤ ∧
     Function.Bijective (fun x : ZMod roasbeefMain384k1.n => x.val • G_roasbeefMain384k1)) ∧
    (addOrderOf G_roasbeefSmallC384k1 = roasbeefSmallC384k1.n ∧
     (AddSubgroup.zmultiples G_roasbeefSmallC384k1).index = 1 ∧
     Fintype.card roasbeefSmallC384k1.curve.toAffine.Point = roasbeefSmallC384k1.n ∧
     AddSubgroup.zmultiples G_roasbeefSmallC384k1 = ⊤ ∧
     Function.Bijective (fun x : ZMod roasbeefSmallC384k1.n => x.val • G_roasbeefSmallC384k1)) ∧
    (addOrderOf G_roasbeefLeanCert384k1 = roasbeefLeanCert384k1.n ∧
     (AddSubgroup.zmultiples G_roasbeefLeanCert384k1).index = 1 ∧
     Fintype.card roasbeefLeanCert384k1.curve.toAffine.Point = roasbeefLeanCert384k1.n ∧
     AddSubgroup.zmultiples G_roasbeefLeanCert384k1 = ⊤ ∧
     Function.Bijective (fun x : ZMod roasbeefLeanCert384k1.n => x.val • G_roasbeefLeanCert384k1)) := by
  have h1 := @PrimeOrderJ0Curve.cofactor_one_of_point roasbeefTwistOptB11Unconditional
    ⟨roasbeefTwistOptB11_p_prime⟩ (inferInstance : Fintype roasbeefTwistOptB11.curve.toAffine.Point)
    G_roasbeefTwistOptB11 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefTwistOptB11_n_nsmul_G
  have hb1 := @PrimeOrderJ0Curve.curve_bijective_zmod roasbeefTwistOptB11Unconditional
    ⟨roasbeefTwistOptB11_p_prime⟩ (inferInstance : Fintype roasbeefTwistOptB11.curve.toAffine.Point)
    G_roasbeefTwistOptB11 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefTwistOptB11_n_nsmul_G
  have h2 := @PrimeOrderJ0Curve.cofactor_one_of_point callebtc384k1Unconditional
    ⟨callebtc384k1_p_prime⟩ (inferInstance : Fintype callebtc384k1.curve.toAffine.Point)
    G_callebtc384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) callebtc384k1_n_nsmul_G
  have hb2 := @PrimeOrderJ0Curve.curve_bijective_zmod callebtc384k1Unconditional
    ⟨callebtc384k1_p_prime⟩ (inferInstance : Fintype callebtc384k1.curve.toAffine.Point)
    G_callebtc384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) callebtc384k1_n_nsmul_G
  have h3 := @PrimeOrderJ0Curve.cofactor_one_of_point roasbeefMain384k1Unconditional
    ⟨roasbeefMain384k1_p_prime⟩ (inferInstance : Fintype roasbeefMain384k1.curve.toAffine.Point)
    G_roasbeefMain384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefMain384k1_n_nsmul_G
  have hb3 := @PrimeOrderJ0Curve.curve_bijective_zmod roasbeefMain384k1Unconditional
    ⟨roasbeefMain384k1_p_prime⟩ (inferInstance : Fintype roasbeefMain384k1.curve.toAffine.Point)
    G_roasbeefMain384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefMain384k1_n_nsmul_G
  have h4 := @PrimeOrderJ0Curve.cofactor_one_of_point roasbeefSmallC384k1Unconditional
    ⟨roasbeefSmallC384k1_p_prime⟩ (inferInstance : Fintype roasbeefSmallC384k1.curve.toAffine.Point)
    G_roasbeefSmallC384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefSmallC384k1_n_nsmul_G
  have hb4 := @PrimeOrderJ0Curve.curve_bijective_zmod roasbeefSmallC384k1Unconditional
    ⟨roasbeefSmallC384k1_p_prime⟩ (inferInstance : Fintype roasbeefSmallC384k1.curve.toAffine.Point)
    G_roasbeefSmallC384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefSmallC384k1_n_nsmul_G
  have h5 := @PrimeOrderJ0Curve.cofactor_one_of_point roasbeefLeanCert384k1Unconditional
    ⟨roasbeefLeanCert384k1_p_prime⟩ (inferInstance : Fintype roasbeefLeanCert384k1.curve.toAffine.Point)
    G_roasbeefLeanCert384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefLeanCert384k1_n_nsmul_G
  have hb5 := @PrimeOrderJ0Curve.curve_bijective_zmod roasbeefLeanCert384k1Unconditional
    ⟨roasbeefLeanCert384k1_p_prime⟩ (inferInstance : Fintype roasbeefLeanCert384k1.curve.toAffine.Point)
    G_roasbeefLeanCert384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _) roasbeefLeanCert384k1_n_nsmul_G
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, hb1⟩,
         ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, hb2⟩,
         ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, hb3⟩,
         ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, hb4⟩,
         ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2, hb5⟩⟩

/-! ### 3B. Unconditional Cheon Immunity Discharges & Exact 383-Bit MOV / Doubling Orders -/

/-- **Unconditional Cheon `n - 1` Immunity Floor for `Roasbeef Twist-Optimal b=11`:**
Eliminates `(hq : Nat.Prime q373_twistOpt)` from `Secp384k1CurveFloor.roasbeefTwistOptB11_cheon_nm1_floor`!
EVERY divisor `d ∣ roasbeefTwistOptB11.n - 1` unconditionally satisfies `2^186 < cheonCost n d`
and `2^186 < cheonSDHCost n d`. -/
theorem roasbeefTwistOptB11_cheon_nm1_floor_unconditional
    {d : ℕ} (hdvd : d ∣ roasbeefTwistOptB11.n - 1) :
    2 ^ 186 < cheonCost roasbeefTwistOptB11.n d ∧
    2 ^ 186 < cheonSDHCost roasbeefTwistOptB11.n d :=
  roasbeefTwistOptB11_cheon_nm1_floor q373_twistOpt_prime hdvd

/-- **Unconditional `> 2^56×` Cheon Separation (`Roasbeef Twist-Optimal b=11` vs `callebtc/secp384k1`):**
Eliminates `(hq : Nat.Prime q373_twistOpt)` from `callebtc_vs_roasbeefTwistOptB11_cheon_separation`! -/
theorem callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional
    {d : ℕ} (hdvd : d ∣ roasbeefTwistOptB11.n - 1) :
    2 ^ 56 * cheonCost callebtc384k1.n d_calle_nm1 < cheonCost roasbeefTwistOptB11.n d :=
  callebtc_vs_roasbeefTwistOptB11_cheon_separation q373_twistOpt_prime hdvd

/-- **Exact 383-Bit MOV Embedding Degree on `Roasbeef Twist-Optimal b=11` (Unconditional):**
Certifies `orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) = (n - 1) / 2 > 2^382`! -/
theorem roasbeefTwistOptB11_embedding_degree_exact :
    orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) =
      (roasbeefTwistOptB11.n - 1) / 2 ∧
    2 ^ 382 < orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) := by
  have hord : orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) =
      (roasbeefTwistOptB11.n - 1) / 2 := by
    apply orderOf_eq_of_factorProd (fuel := 384) (by decide) (by decide) (by decide)
      [(2, 3), (3, 1), (7, 2), (q373_twistOpt, 1)]
      (by decide)
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact q373_twistOpt_prime
    · decide
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact ⟨hord, by rw [hord]; decide⟩

/-- **Exact 382-Bit Doubling-Orbit Period on `Roasbeef Twist-Optimal b=11` (Unconditional):**
Certifies `orderOf (2 : ZMod roasbeefTwistOptB11.n) = (n - 1) / 4 > 2^381`! -/
theorem roasbeefTwistOptB11_doubling_order_exact :
    orderOf (2 : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 4 ∧
    2 ^ 381 < orderOf (2 : ZMod roasbeefTwistOptB11.n) := by
  have hord : orderOf (2 : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 4 := by
    apply orderOf_eq_of_factorProd (fuel := 384) (by decide) (by decide) (by decide)
      [(2, 2), (3, 1), (7, 2), (q373_twistOpt, 1)]
      (by decide)
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact q373_twistOpt_prime
    · decide
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact ⟨hord, by rw [hord]; decide⟩

/-- **Exact 383-Bit MOV Embedding Degree on `Roasbeef Lean-Certified` (Unconditional):**
Certifies `orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) = (n - 1) / 2 > 2^382`! -/
theorem roasbeefLeanCert384k1_embedding_degree_exact :
    orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) =
      (roasbeefLeanCert384k1.n - 1) / 2 ∧
    2 ^ 382 < orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) := by
  have hord : orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) =
      (roasbeefLeanCert384k1.n - 1) / 2 := by
    apply orderOf_eq_of_factorProd (fuel := 384) (by decide) (by decide) (by decide)
      [(2, 1), (3, 1), (7, 1), (1571, 1), (15937, 1), (1948091, 1), (q333_leanCert, 1)]
      (by decide)
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact pock_prime_1948091
      · exact q333_leanCert_prime
    · decide
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact ⟨hord, by rw [hord]; decide⟩

/-- **Exact 383-Bit Doubling-Orbit Period on `Roasbeef Lean-Certified` (Unconditional):**
Certifies `orderOf (2 : ZMod roasbeefLeanCert384k1.n) = (n - 1) / 3 > 2^382`! -/
theorem roasbeefLeanCert384k1_doubling_order_exact :
    orderOf (2 : ZMod roasbeefLeanCert384k1.n) = (roasbeefLeanCert384k1.n - 1) / 3 ∧
    2 ^ 382 < orderOf (2 : ZMod roasbeefLeanCert384k1.n) := by
  have hord : orderOf (2 : ZMod roasbeefLeanCert384k1.n) = (roasbeefLeanCert384k1.n - 1) / 3 := by
    apply orderOf_eq_of_factorProd (fuel := 384) (by decide) (by decide) (by decide)
      [(2, 2), (7, 1), (1571, 1), (15937, 1), (1948091, 1), (q333_leanCert, 1)]
      (by decide)
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact pock_prime_1948091
      · exact q333_leanCert_prime
    · decide
    · intro x hx; simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact ⟨hord, by rw [hord]; decide⟩

/-! ### 3C. 100% Unconditional Sharp Weil Additive Exponential-Sum Bounds on ALL FIVE 384-Bit `secp384k1` Curves -/

/-- **100% Unconditional Sharp Weil Bound on Literal `Roasbeef Twist-Optimal b=11` (`≤ 4√p` / `≤ 3√p`):**
Exact 384-bit `secp384k1` peer to `Track18.secp256k1_expSum_sharp_weil` and
`P521UnconditionalWeil.p521_expSum_sharp_weil` — zero primality, cofactor, or Hasse hypotheses! -/
theorem roasbeefTwistOptB11_expSum_sharp_weil
    {ξ η : ZMod roasbeefTwistOptB11.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod roasbeefTwistOptB11.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G_roasbeefTwistOptB11) +
            η * affPointY (k.val • G_roasbeefTwistOptB11)).val : ℂ) /
          (roasbeefTwistOptB11.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (roasbeefTwistOptB11.p : ℝ)
      else 3 * Real.sqrt (roasbeefTwistOptB11.p : ℝ) :=
  cofactor_one_expSum_sharp_weil (p := roasbeefTwistOptB11.p) (n := roasbeefTwistOptB11.n)
    (by decide) (0 : ZMod roasbeefTwistOptB11.p) (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)
    (j0_curve_Δ_ne_zero (by decide) (by decide))
    G_roasbeefTwistOptB11 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    roasbeefTwistOptB11_n_nsmul_G (by decide) (by decide) ξ η hξη

/-- **100% Unconditional Sharp Weil Bound on Literal `callebtc/secp384k1` (`≤ 4√p` / `≤ 3√p`).** -/
theorem callebtc384k1_expSum_sharp_weil
    {ξ η : ZMod callebtc384k1.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod callebtc384k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G_callebtc384k1) +
            η * affPointY (k.val • G_callebtc384k1)).val : ℂ) /
          (callebtc384k1.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (callebtc384k1.p : ℝ)
      else 3 * Real.sqrt (callebtc384k1.p : ℝ) :=
  cofactor_one_expSum_sharp_weil (p := callebtc384k1.p) (n := callebtc384k1.n)
    (by decide) (0 : ZMod callebtc384k1.p) (callebtc384k1.b : ZMod callebtc384k1.p)
    (j0_curve_Δ_ne_zero (by decide) (by decide))
    G_callebtc384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    callebtc384k1_n_nsmul_G (by decide) (by decide) ξ η hξη

/-- **100% Unconditional Sharp Weil Bound on Literal `Roasbeef Main` (`≤ 4√p` / `≤ 3√p`).** -/
theorem roasbeefMain384k1_expSum_sharp_weil
    {ξ η : ZMod roasbeefMain384k1.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod roasbeefMain384k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G_roasbeefMain384k1) +
            η * affPointY (k.val • G_roasbeefMain384k1)).val : ℂ) /
          (roasbeefMain384k1.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (roasbeefMain384k1.p : ℝ)
      else 3 * Real.sqrt (roasbeefMain384k1.p : ℝ) :=
  cofactor_one_expSum_sharp_weil (p := roasbeefMain384k1.p) (n := roasbeefMain384k1.n)
    (by decide) (0 : ZMod roasbeefMain384k1.p) (roasbeefMain384k1.b : ZMod roasbeefMain384k1.p)
    (j0_curve_Δ_ne_zero (by decide) (by decide))
    G_roasbeefMain384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    roasbeefMain384k1_n_nsmul_G (by decide) (by decide) ξ η hξη

/-- **100% Unconditional Sharp Weil Bound on Literal `Roasbeef Smallest-c` (`≤ 4√p` / `≤ 3√p`).** -/
theorem roasbeefSmallC384k1_expSum_sharp_weil
    {ξ η : ZMod roasbeefSmallC384k1.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod roasbeefSmallC384k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G_roasbeefSmallC384k1) +
            η * affPointY (k.val • G_roasbeefSmallC384k1)).val : ℂ) /
          (roasbeefSmallC384k1.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (roasbeefSmallC384k1.p : ℝ)
      else 3 * Real.sqrt (roasbeefSmallC384k1.p : ℝ) :=
  cofactor_one_expSum_sharp_weil (p := roasbeefSmallC384k1.p) (n := roasbeefSmallC384k1.n)
    (by decide) (0 : ZMod roasbeefSmallC384k1.p) (roasbeefSmallC384k1.b : ZMod roasbeefSmallC384k1.p)
    (j0_curve_Δ_ne_zero (by decide) (by decide))
    G_roasbeefSmallC384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    roasbeefSmallC384k1_n_nsmul_G (by decide) (by decide) ξ η hξη

/-- **100% Unconditional Sharp Weil Bound on Literal `Roasbeef Lean-Certified` (`≤ 4√p` / `≤ 3√p`).** -/
theorem roasbeefLeanCert384k1_expSum_sharp_weil
    {ξ η : ZMod roasbeefLeanCert384k1.p} (hξη : ξ ≠ 0 ∨ η ≠ 0) :
    ‖∑ k ∈ (Finset.univ : Finset (ZMod roasbeefLeanCert384k1.n)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ξ * affPointX (k.val • G_roasbeefLeanCert384k1) +
            η * affPointY (k.val • G_roasbeefLeanCert384k1)).val : ℂ) /
          (roasbeefLeanCert384k1.p : ℂ))‖ ≤
      if η ≠ 0 then 4 * Real.sqrt (roasbeefLeanCert384k1.p : ℝ)
      else 3 * Real.sqrt (roasbeefLeanCert384k1.p : ℝ) :=
  cofactor_one_expSum_sharp_weil (p := roasbeefLeanCert384k1.p) (n := roasbeefLeanCert384k1.n)
    (by decide) (0 : ZMod roasbeefLeanCert384k1.p)
    (roasbeefLeanCert384k1.b : ZMod roasbeefLeanCert384k1.p)
    (j0_curve_Δ_ne_zero (by decide) (by decide))
    G_roasbeefLeanCert384k1 (WeierstrassCurve.Affine.Point.some_ne_zero _)
    roasbeefLeanCert384k1_n_nsmul_G (by decide) (by decide) ξ η hξη

/-! ## Section 4: Upgrade B8 — Unconditional Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Dynamic PC / Gröbner-Basis Floors on ALL FIVE `secp384k1` Curves -/

private lemma lt_choose_of_mul_lt_descFactorial {n r M : ℕ}
    (h : M * r.factorial < n.descFactorial r) : M < Nat.choose n r := by
  have hmul : M * r.factorial < Nat.choose n r * r.factorial := by
    rwa [Nat.mul_comm (Nat.choose n r), ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_eq_of_descFactorial {n r v : ℕ}
    (h : n.descFactorial r = v * r.factorial) : Nat.choose n r = v := by
  have h1 : r.factorial * Nat.choose n r = r.factorial * v := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, h, Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) h1

private lemma zmod_natCast_ne_zero_of_lt {p m : ℕ} (hp : 1 ≤ m) (hlt : m < p) :
    (m : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h
  have hle : p ≤ m := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Kernel-Verified 384-Bit `secp384k1` Macaulay Matrix Widths & Sparse PC Size Arithmetic:**
* `S₃` (`k = 128`, locked at `D = 66`, required `≥ 67`): `2^208 < C(256, 67)` (`log₂ ≈ 208.17 > 207 > 192`).
* `S₄` (`k = 96`, locked at `D = 57`, required `≥ 58`): `2^204 < C(288, 58)` (`log₂ ≈ 204.62 > 192`).
* Exact sparse PC monomial-size thresholds:
  - `S₃` (`T = 79, D = 25`): `17,046,077,302,411 > 2^43` (`log₂ ≈ 43.95`),
  - `S₄` (`T = 91, D = 12`): `26,981,184,434,653,034,496 > 2^64` (`log₂ ≈ 64.55`). -/
theorem secp384k1_macaulay_and_sparse_arithmetic :
    2 ^ 208 < Nat.choose 256 67 ∧
    2 ^ 204 < Nat.choose 288 58 ∧
    2 ^ 43 < (17046077302411 : ℕ) ∧
    2 ^ 64 < (26981184434653034496 : ℕ) := by
  refine ⟨lt_choose_of_mul_lt_descFactorial (by decide),
          lt_choose_of_mul_lt_descFactorial (by decide),
          by decide, by decide⟩

/-- Reusable 384-bit prime-field Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) dynamic PC lockout helper
for any prime `p > 200` and any `j = 0` parameter `b : ZMod p`. -/
private theorem j0_384_semaev_pc_core {p : ℕ} [Fact p.Prime] (hp200 : 200 < p) (b : ZMod p) :
    (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ : ZMod p) (w : ∀ _ : Fin 2, Fin 128 → ZMod p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem b)
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
      ¬ MultidegPC (k := fun _ => 128) hB2 rem ![64, 64] P (mBoxOne (k := fun _ => 128) hB2) ∧
      ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
        17046077302411 ≤ proofMonomialSize L) ∧
    (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ c₂ : ZMod p) (w : ∀ _ : Fin 3, Fin 96 → ZMod p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem b)
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
        (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
      ¬ MultidegPC (k := fun _ => 96) hB2 rem ![49, 49, 49] P (mBoxOne (k := fun _ => 96) hB2) ∧
      ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
        26981184434653034496 ≤ proofMonomialSize L) := by
  constructor
  · -- S₃ (k = 128): locked at total degree D = 66 and multidegree (64, 64);
    -- sparse PC size via multideg at T = 79, D = 25 (`C(128, 26) / C(49, 26) ≥ 17,046,077,302,411`)
    intro rem hrem0 xR c₀ c₁ w hw hB2 P
    have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ 128 → (m : ZMod p) ≠ 0 :=
      fun m h1 h2 => zmod_natCast_ne_zero_of_lt h1 (by omega)
    have hS3 := semaevS3_pc_degree_and_size_unconditional hB2 hchar rem hrem0 0 b xR c₀ c₁ w hw
    refine ⟨hS3.1 66 (by omega) (by omega),
            hS3.2.1 ![64, 64] (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide),
            fun L hL h1 => ?_⟩
    have hsz := hS3.2.2.1 79 25 L (by omega) (by omega) (by omega) hL h1
    have hmul_f : 17046077302411 * Nat.choose 49 26 ≤ Nat.choose 128 26 := by
      have hpos := Nat.factorial_pos 26
      apply Nat.le_of_mul_le_mul_left _ hpos
      have hL_id : (26 : ℕ).factorial * (17046077302411 * Nat.choose 49 26) =
          17046077302411 * (49 : ℕ).descFactorial 26 := by
        rw [← Nat.mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hR_id : (26 : ℕ).factorial * Nat.choose 128 26 = (128 : ℕ).descFactorial 26 :=
        (Nat.descFactorial_eq_factorial_mul_choose 128 26).symm
      rw [hL_id, hR_id]
      decide
    rw [show 128 - 79 = 49 by omega, show 25 + 1 = 26 by omega] at hsz
    exact Nat.le_of_mul_le_mul_right (le_trans hmul_f hsz) (Nat.choose_pos (by omega))
  · -- S₄ (k = 96): locked at total degree D = 57 and multidegree (49, 49, 49);
    -- sparse PC size via totalDeg at T = 91, D = 12 (`C(96, 91)^3 / (C(91, 91) * C(92, 91)^2)`)
    intro rem hrem0 xR c₀ c₁ c₂ w hw hB2 P
    have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ 96 → (m : ZMod p) ≠ 0 :=
      fun m h1 h2 => zmod_natCast_ne_zero_of_lt h1 (by omega)
    have hS4 := semaevS4_pc_degree_and_size_unconditional hB2 hchar rem hrem0 0 b xR c₀ c₁ c₂ w hw
    refine ⟨hS4.1 57 (by omega) (by omega),
            hS4.2.1 ![49, 49, 49] (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide),
            fun L hL h1 => ?_⟩
    have hsz := hS4.2.2.2 91 12 L (by omega) (by omega) hL h1
    have hC96 : Nat.choose 96 91 = 61124064 := by
      rw [← Nat.choose_symm (by omega : 91 ≤ 96)]
      exact choose_eq_of_descFactorial (by decide)
    have hC92 : Nat.choose 92 91 = 92 := by
      rw [← Nat.choose_symm (by omega : 91 ≤ 92)]; decide
    have hC91 : Nat.choose 91 91 = 1 := Nat.choose_self 91
    have hred : (12 + 1) / 3 = 4 ∧ (12 + 1) % 3 = 1 := by decide
    rw [hred.1, hred.2, pow_one, show 3 - 1 = 2 by omega, show 96 - (4 + 1) = 91 by omega,
        show 96 - 4 = 92 by omega, hC96, hC92, hC91, one_mul] at hsz
    have hdiv : 26981184434653034496 * 92 ^ 2 ≤ 61124064 ^ 3 := by decide
    exact Nat.le_of_mul_le_mul_right (le_trans hdiv hsz) (by decide : 0 < 92 ^ 2)

/-- **HEADLINE B8A — Literal `Roasbeef Twist-Optimal b=11` (`y² = x³ + 11` over `𝔽_{2^384 - 3474933}`)
Unconditional Radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Direct Dynamic PC Lockout:**
Zero primality hypotheses, zero Fröberg / semi-regularity conjectures! Applies to direct dynamic
PC refutations deriving `1` over radix-2 (`B = 2`) affine factor-base encodings with `rem a j 0 = 0`
and nonzero weights `w i j ≠ 0`:
* `S₃` (`k = 128`): locked at total degree `D = 66` (`D_PC ≥ 67`) & multidegree `(64, 64)`,
  dense Macaulay layer count `C(256, 67) > 2^208 > 2^192`, unbounded-degree sparse PC monomial size
  `≥ 17,046,077,302,411` (`> 2^43`).
* `S₄` (`k = 96`): locked at total degree `D = 57` (`D_PC ≥ 58`) & multidegree `(49, 49, 49)`,
  dense Macaulay layer count `C(288, 58) > 2^204 > 2^192`, unbounded-degree sparse PC monomial size
  `≥ 26,981,184,434,653,034,496` (`> 2^64`).
* Plus exact `S₄` perfect-square leading coefficient (`semaevS3^2`) & quartic discriminant identity! -/
theorem roasbeefTwistOptB11_semaev_pc_floor :
    (2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
    (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod roasbeefTwistOptB11.p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod roasbeefTwistOptB11.p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
      ¬ MultidegPC (k := fun _ => 128) hB2 rem ![64, 64] P (mBoxOne (k := fun _ => 128) hB2) ∧
      ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
        17046077302411 ≤ proofMonomialSize L) ∧
    (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod roasbeefTwistOptB11.p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ c₂ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod roasbeefTwistOptB11.p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
        (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
      ¬ MultidegPC (k := fun _ => 96) hB2 rem ![49, 49, 49] P (mBoxOne (k := fun _ => 96) hB2) ∧
      ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
        26981184434653034496 ≤ proofMonomialSize L) ∧
    (∀ x₁ x₂ x₄ : ZMod roasbeefTwistOptB11.p,
      (semaevS4Coeffs (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄).1 =
        semaevS3 (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄ ^ 2 ∧
      let (c₄, c₃, c₂, c₁, c₀) :=
        semaevS4Coeffs (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄
      let θ₁ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄
      let θ₂ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₁ x₄ x₂
      let θ₃ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₂ x₄ x₁
      quarticDisc c₄ c₃ c₂ c₁ c₀ = ((θ₁ - θ₂) * (θ₂ - θ₃) * (θ₃ - θ₁)) ^ 2) := by
  have hcore := j0_384_semaev_pc_core (p := roasbeefTwistOptB11.p) (by decide) (11 : ZMod roasbeefTwistOptB11.p)
  exact ⟨⟨secp384k1_macaulay_and_sparse_arithmetic.1, secp384k1_macaulay_and_sparse_arithmetic.2.1⟩,
         hcore.1, hcore.2,
         fun x₁ x₂ x₄ => ⟨semaevS4_lc_eq_sq 0 11 x₁ x₂ x₄, semaevS4_disc_is_perfect_square 0 11 x₁ x₂ x₄⟩⟩

/-- **HEADLINE B8B — Simultaneous Unconditional Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Dynamic PC /
Gröbner-Basis Lockout Across ALL FIVE 384-Bit `secp384k1` Curves (Zero Primality Hypotheses!):**
Instantiates Ben Carman's `SemaevPCGroebnerFloor` simultaneously on `callebtc384k1`,
`roasbeefMain384k1`, `roasbeefSmallC384k1`, `roasbeefTwistOptB11`, and `roasbeefLeanCert384k1`,
with EVERY curve's `[Fact c.p.Prime]` discharged unconditionally via Section 2's ECPP proofs! -/
theorem all_secp384k1_semaev_pc_and_macaulay_floors :
    (2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
    (∀ c ∈ allSecp384k1Candidates,
      ∃ _ : Fact c.p.Prime,
        (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod c.p)
           (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
           (xR c₀ c₁ : ZMod c.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod c.p)
           (_hw : ∀ i j, w i j ≠ 0),
          let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
          let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (c.b : ZMod c.p))
            (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
          ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
          ¬ MultidegPC (k := fun _ => 128) hB2 rem ![64, 64] P (mBoxOne (k := fun _ => 128) hB2) ∧
          ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
            17046077302411 ≤ proofMonomialSize L) ∧
        (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod c.p)
           (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
           (xR c₀ c₁ c₂ : ZMod c.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod c.p)
           (_hw : ∀ i j, w i j ≠ 0),
          let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
          let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (c.b : ZMod c.p))
            (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
            (boxConst hB2 rem xR)).val
          ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
          ¬ MultidegPC (k := fun _ => 96) hB2 rem ![49, 49, 49] P (mBoxOne (k := fun _ => 96) hB2) ∧
          ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
            26981184434653034496 ≤ proofMonomialSize L)) := by
  refine ⟨⟨secp384k1_macaulay_and_sparse_arithmetic.1, secp384k1_macaulay_and_sparse_arithmetic.2.1⟩, ?_⟩
  intro c hc
  simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨inferInstance, j0_384_semaev_pc_core (p := callebtc384k1.p) (by decide) (callebtc384k1.b : ZMod callebtc384k1.p)⟩
  · exact ⟨inferInstance, j0_384_semaev_pc_core (p := roasbeefMain384k1.p) (by decide) (roasbeefMain384k1.b : ZMod roasbeefMain384k1.p)⟩
  · exact ⟨inferInstance, j0_384_semaev_pc_core (p := roasbeefSmallC384k1.p) (by decide) (roasbeefSmallC384k1.b : ZMod roasbeefSmallC384k1.p)⟩
  · exact ⟨inferInstance, j0_384_semaev_pc_core (p := roasbeefTwistOptB11.p) (by decide) (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)⟩
  · exact ⟨inferInstance, j0_384_semaev_pc_core (p := roasbeefLeanCert384k1.p) (by decide) (roasbeefLeanCert384k1.b : ZMod roasbeefLeanCert384k1.p)⟩

/-! ## Section 5: Zero-Hypothesis `roasbeefTwistOptB11` (`secp384k1`) Seven-Shield Semaev PC Fortress -/

/-- Unconditional Shoup–Maurer GGM `> 2^191` query floor on `roasbeefTwistOptB11` (zero primality hypotheses). -/
theorem roasbeefTwistOptB11_shoup_ggm_unconditional
    {G : Type} [AddCommGroup G] [Module (ZMod roasbeefTwistOptB11.n) G] [DecidableEq G]
    (g : G) (hg : g ≠ 0)
    (A : OracleComp (genSpec (ZMod roasbeefTwistOptB11.n) groupSig) (ZMod roasbeefTwistOptB11.n))
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q)
    (hprob : (1 : ℝ≥0∞) / 2 ≤
      Pr{let b ← dlogExperiment g (DLogAdversary.ofGeneric (F := ZMod roasbeefTwistOptB11.n) (G := G) A)}[b = true]) :
    2 ^ 191 < q :=
  secp384k1_shoup_ggm_half_gt_2pow191 (by decide) g hg A q hq hprob

/-- Unconditional GLV-6 Orbit-Equivariant GGM `> 2^190` query floor on `roasbeefTwistOptB11` (zero primality hypotheses). -/
theorem roasbeefTwistOptB11_glv6_ggm_unconditional
    {q : ℕ} (A : GLVGenericAdv roasbeefTwistOptB11.n q)
    (hprob : roasbeefTwistOptB11.n ≤ 2 * glvWinCount (glvRoasbeefTwistOptB11.lam : ZMod roasbeefTwistOptB11.n) A) :
    2 ^ 190 < q :=
  secp384k1_glv6_ggm_half_gt_2pow190 (by decide) (glvRoasbeefTwistOptB11.lam : ZMod roasbeefTwistOptB11.n) A hprob

/-- Unconditional Auxiliary-Input GGM `S · T²` Precomputation Vise on `roasbeefTwistOptB11` (zero primality hypotheses). -/
theorem roasbeefTwistOptB11_ai_ggm_unconditional
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = roasbeefTwistOptB11.n)
    {S T : ℕ} (A : AIGenericAdversary roasbeefTwistOptB11.n L S T)
    (hprob : roasbeefTwistOptB11.n.factorial * roasbeefTwistOptB11.n ≤ 2 * aiTotalWinCount A) :
    (roasbeefTwistOptB11.n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
    (S ≤ T → 2 ^ 126 < T) ∧
    (S ≤ 2 ^ 64 → 2 ^ 157 < T) ∧
    (S = 0 → 2 ^ 189 < T) :=
  secp384k1_ai_ggm_floors (by decide) hcardL A hprob

/-- Unconditional Pointcheval–Stern Schnorr EUF-CMA & `+127`-bit Fiat–Shamir soundness jump on
`roasbeefTwistOptB11` (zero primality hypotheses). -/
theorem roasbeefTwistOptB11_schnorr_euf_cma_unconditional
    {G : Type} [AddCommGroup G] [Module (ZMod roasbeefTwistOptB11.n) G]
    [Fintype G] [DecidableEq G] [SampleableType G]
    (g : G) (hg : Function.Bijective (fun x : ZMod roasbeefTwistOptB11.n => x • g))
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (Schnorr.signature (ZMod roasbeefTwistOptB11.n) G g M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G)
      (Chal := ZMod roasbeefTwistOptB11.n) (S' := G × ZMod roasbeefTwistOptB11.n) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := G) (Chal := ZMod roasbeefTwistOptB11.n) M) adv -
      ((qS : ENNReal) * (qS + qH) * ((roasbeefTwistOptB11.n : ℝ≥0∞)⁻¹))
    (eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod roasbeefTwistOptB11.n)) ≤
      Pr{let x ← dlogExperiment g (Schnorr.dlogReduction (ZMod roasbeefTwistOptB11.n) G g M adv qH)}[x = true]) ∧
    (2 ^ 127 * Secp256k1.n < roasbeefTwistOptB11.n) := by
  refine ⟨?_, by decide⟩
  have h := Schnorr.signature_euf_cma (F := ZMod roasbeefTwistOptB11.n) (G := G) g hg M adv qS qH hQ
  simpa [ZMod.card] using h

/-- **CAPSTONE 1 — 100% Unconditional Zero-Hypothesis `roasbeefTwistOptB11` (`secp384k1`)
Seven-Shield Semaev PC Cryptographic Fortress (`roasbeefTwistOptB11_seven_shield_semaev_pc_fortress`):**
Eliminates ALL primality and cofactor caveats and unifies seven cryptographic shields directly in its
signature (accompanied by standalone companion theorems `roasbeefTwistOptB11_shoup_ggm_unconditional`
for Shoup–Maurer GGM `> 2^191` and `roasbeefTwistOptB11_schnorr_euf_cma_unconditional` for the
Pointcheval–Stern Schnorr EUF-CMA reduction):
1. **Shield 1 (ECPP/Pocklington Primality, Hasse `n < p` Cofactor-1 Group & Sharp Weil Bound):**
   `p, n, q373_twistOpt, qTwRoasbeefTwistOpt` all unconditionally prime, `AlgebraicCoreValid`,
   `GLVCubeRootValid`, concrete generator `G` (`x = 2`) with `#E = n`, cofactor `h = 1`, `⟨G⟩ = ⊤`,
   `ZMod n ≃ E(𝔽_p)`, and sharp Weil exponential-sum bound (`≤ 4√p` / `≤ 3√p`).
2. **Shield 2 (GLV-6 Orbit-Equivariant GGM `> 2^190` & `+63`-Bit Pollard-Rho Jump; companion
   Shoup–Maurer GGM `> 2^191` proved in `roasbeefTwistOptB11_shoup_ggm_unconditional`).**
3. **Shield 3 (Auxiliary-Input `S · T²` Precomputation Vise: `2^126`, `2^157`, `2^189`).**
4. **Shield 4 (`+127`-Bit Group-Order / Fiat–Shamir Soundness Jump; companion Pointcheval–Stern
   Schnorr EUF-CMA reduction proved in `roasbeefTwistOptB11_schnorr_euf_cma_unconditional`).**
5. **Shield 5 (Universal Cheon `n - 1` Immunity `> 2^186`, `> 2^56×` over `callebtc`, & Exact
   383-Bit MOV Embedding Degree `(n - 1) / 2 > 2^382` + 382-Bit Doubling Orbit).**
6. **Shield 6 (Optimal `h₃ = 3` Quadratic Twist & Unconditional 383-Bit Twist Prime `qTw`,
   `2^191 < √qTw`, `+81`-Bit Twist Upgrade over `secp256k1`).**
7. **Shield 7 (Unconditional Radix-2 Direct Dynamic PC Lockout on Semaev `S₃` (`k = 128`, `D ≥ 67`,
   dense Macaulay layer count `C(256, 67) > 2^208`, sparse PC size `≥ 17,046,077,302,411 > 2^43`)
   & `S₄` (`k = 96`, `D ≥ 58`, dense Macaulay layer count `C(288, 58) > 2^204`, sparse PC size
   `≥ 26,981,184,434,653,034,496 > 2^64`) + Free-Oracle Index-Calculus Floor).** -/
theorem roasbeefTwistOptB11_seven_shield_semaev_pc_fortress :
    -- Shield 1: 4 unconditional primes + Hasse n < p cofactor-1 generator + GLV + sharp Weil bound
    ((Nat.Prime roasbeefTwistOptB11.p ∧ Nat.Prime roasbeefTwistOptB11.n ∧
      Nat.Prime q373_twistOpt ∧ Nat.Prime qTwRoasbeefTwistOpt) ∧
     AlgebraicCoreValid roasbeefTwistOptB11 ∧
     GLVCubeRootValid roasbeefTwistOptB11 glvRoasbeefTwistOptB11 ∧
     (roasbeefTwistOptB11.n < roasbeefTwistOptB11.p ∧
      addOrderOf G_roasbeefTwistOptB11 = roasbeefTwistOptB11.n ∧
      (AddSubgroup.zmultiples G_roasbeefTwistOptB11).index = 1 ∧
      Fintype.card roasbeefTwistOptB11.curve.toAffine.Point = roasbeefTwistOptB11.n ∧
      Function.Bijective (fun x : ZMod roasbeefTwistOptB11.n => x.val • G_roasbeefTwistOptB11)) ∧
     (∀ (ξ η : ZMod roasbeefTwistOptB11.p), ξ ≠ 0 ∨ η ≠ 0 →
      ‖∑ k ∈ (Finset.univ : Finset (ZMod roasbeefTwistOptB11.n)).erase 0,
          Complex.exp (2 * Real.pi * Complex.I *
            ((ξ * affPointX (k.val • G_roasbeefTwistOptB11) +
              η * affPointY (k.val • G_roasbeefTwistOptB11)).val : ℂ) /
            (roasbeefTwistOptB11.p : ℂ))‖ ≤
        if η ≠ 0 then 4 * Real.sqrt (roasbeefTwistOptB11.p : ℝ)
        else 3 * Real.sqrt (roasbeefTwistOptB11.p : ℝ))) ∧
    -- Shield 2: GLV-6 Orbit-Equivariant GGM (> 2^190) & 384-bit Pollard-rho jump (+63 bits over secp256k1)
    ((∀ (q : ℕ) (A : GLVGenericAdv roasbeefTwistOptB11.n q),
        roasbeefTwistOptB11.n ≤
          2 * glvWinCount (glvRoasbeefTwistOptB11.lam : ZMod roasbeefTwistOptB11.n) A →
        2 ^ 190 < q) ∧
     2 ^ 63 * Nat.sqrt secp256k1.n < Nat.sqrt roasbeefTwistOptB11.n) ∧
    -- Shield 3: Auxiliary-Input S · T^2 Precomputation Vise (2^126 / 2^157 / 2^189)
    (∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = roasbeefTwistOptB11.n →
      ∀ (S T : ℕ) (A : AIGenericAdversary roasbeefTwistOptB11.n L S T),
        roasbeefTwistOptB11.n.factorial * roasbeefTwistOptB11.n ≤ 2 * aiTotalWinCount A →
        (roasbeefTwistOptB11.n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
        (S ≤ T → 2 ^ 126 < T) ∧ (S ≤ 2 ^ 64 → 2 ^ 157 < T) ∧ (S = 0 → 2 ^ 189 < T)) ∧
    -- Shield 4: Group-order / Fiat-Shamir soundness jump (+127 bits over secp256k1)
    (2 ^ 127 * Secp256k1.n < roasbeefTwistOptB11.n) ∧
    -- Shield 5: Universal Cheon n - 1 immunity (> 2^186, > 2^56x over callebtc) + Exact 383-bit MOV & 382-bit Doubling
    ((∀ d : ℕ, d ∣ roasbeefTwistOptB11.n - 1 →
        2 ^ 186 < cheonCost roasbeefTwistOptB11.n d ∧
        2 ^ 186 < cheonSDHCost roasbeefTwistOptB11.n d ∧
        2 ^ 56 * cheonCost callebtc384k1.n d_calle_nm1 < cheonCost roasbeefTwistOptB11.n d) ∧
     orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 2 ∧
     2 ^ 382 < orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) ∧
     orderOf (2 : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 4 ∧
     2 ^ 381 < orderOf (2 : ZMod roasbeefTwistOptB11.n)) ∧
    -- Shield 6: Optimal h_3 = 3 quadratic twist + unconditional 383-bit twist prime + +81-bit twist upgrade
    ((3 : ℤ) ∣ roasbeefTwistOptB11.twistE3 ∧
     roasbeefTwistOptB11.quadTwistOrder = 3 * qTwRoasbeefTwistOpt ∧
     2 ^ 382 < qTwRoasbeefTwistOpt ∧
     2 ^ 191 < Nat.sqrt qTwRoasbeefTwistOpt ∧
     2 ^ 81 * Nat.sqrt (secp256k1.quadTwistOrder / 114286177161) <
       Nat.sqrt (roasbeefTwistOptB11.quadTwistOrder / 3)) ∧
    -- Shield 7: Unconditional Semaev S_3 (k=128) & S_4 (k=96) Dynamic PC + Macaulay + Free-Oracle IC floor
    ((2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
     (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod roasbeefTwistOptB11.p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod roasbeefTwistOptB11.p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
       ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
         17046077302411 ≤ proofMonomialSize L) ∧
     (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod roasbeefTwistOptB11.p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ c₂ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod roasbeefTwistOptB11.p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
         (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
       ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
         26981184434653034496 ≤ proofMonomialSize L) ∧
     (∀ (F W₂ W₃ : ℕ), 0 < F →
       2 * roasbeefTwistOptB11.n ≤ F * (W₂ - F ^ 2) → F ^ 2 ≤ W₂ →
       6 * roasbeefTwistOptB11.n ≤ F ^ 2 * (W₃ - F ^ 2) → F ^ 2 ≤ W₃ →
       27 * roasbeefTwistOptB11.n ^ 2 ≤ W₂ ^ 3 ∧ 24 * roasbeefTwistOptB11.n ≤ W₃ ^ 2)) := by
  have hcof := all_five_secp384k1_cofactor_one_and_bijective.1
  have hsem := roasbeefTwistOptB11_semaev_pc_floor
  refine ⟨⟨⟨roasbeefTwistOptB11_p_prime, roasbeefTwistOptB11_n_prime,
            q373_twistOpt_prime, qTwRoasbeefTwistOpt_prime⟩,
           roasbeefTwistOptB11_algebraic_core,
           roasbeefTwistOptB11_glv_valid,
           ⟨by decide, hcof.1, hcof.2.1, hcof.2.2.1, hcof.2.2.2.2⟩,
           fun ξ η hξη => roasbeefTwistOptB11_expSum_sharp_weil hξη⟩,
          ⟨fun _ A hprob => roasbeefTwistOptB11_glv6_ggm_unconditional A hprob,
           secp384k1_pollard_rho_gain_ge_2_pow_63 roasbeefTwistOptB11 (by simp [allSecp384k1Candidates])⟩,
          fun _ _ _ hcard _ _ A hprob => roasbeefTwistOptB11_ai_ggm_unconditional hcard A hprob,
          by decide,
          ⟨fun d hdvd =>
            ⟨(roasbeefTwistOptB11_cheon_nm1_floor_unconditional hdvd).1,
             (roasbeefTwistOptB11_cheon_nm1_floor_unconditional hdvd).2,
             callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional hdvd⟩,
           roasbeefTwistOptB11_embedding_degree_exact.1,
           roasbeefTwistOptB11_embedding_degree_exact.2,
           roasbeefTwistOptB11_doubling_order_exact.1,
           roasbeefTwistOptB11_doubling_order_exact.2⟩,
          ⟨roasbeefTwistOptB11Unconditional.twist_cofactor_floor.2.1,
           all_six_quad_twist_cofactors.2.2.2.2.1,
           by decide,
           le_sqrt_of_sq_le (by decide : (2 ^ 191 + 1) ^ 2 ≤ qTwRoasbeefTwistOpt),
           (secp384k1_quad_twist_upgrade_over_secp256k1 roasbeefTwistOptB11 (by simp)).2.2⟩,
          ⟨hsem.1,
           fun rem hrem0 xR c₀ c₁ w hw =>
             ⟨(hsem.2.1 rem hrem0 xR c₀ c₁ w hw).1, (hsem.2.1 rem hrem0 xR c₀ c₁ w hw).2.2⟩,
           fun rem hrem0 xR c₀ c₁ c₂ w hw =>
             ⟨(hsem.2.2.1 rem hrem0 xR c₀ c₁ c₂ w hw).1, (hsem.2.2.1 rem hrem0 xR c₀ c₁ c₂ w hw).2.2⟩,
           fun F W₂ W₃ hF hW2 hW2ge hW3 hW3ge =>
             indexCalculus_freeOracle_m2_m3_floor roasbeefTwistOptB11.n F W₂ W₃ hF hW2 hW2ge hW3 hW3ge⟩⟩

/-! ## Section 6: Zero-Hypothesis `NIST P-521` Seven-Shield Semaev PC Fortress (Unifying PR #1–#5) -/

/-- Unconditional discharge of `BitcoinPQShrincsVsP521Floor.p521_embedding_degree_ge_2_128`
(eliminating `(hn : p521_n.Prime)` via Ben Carman's `P521UnconditionalECPP.p521_n_prime`). -/
theorem p521_embedding_degree_ge_2_128_unconditional :
    474718379618795181125750633442638777134 ∣ orderOf (p521_p : ZMod p521_n) ∧
    2 ^ 128 < orderOf (p521_p : ZMod p521_n) :=
  p521_embedding_degree_ge_2_128 p521_n_prime

/-- Unconditional discharge of `BitcoinPQShrincsVsP521Floor.p521_twist_embedding_degree_ge_2_93`
(eliminating `(hq : p521_q_twist.Prime)` via Ben Carman's `P521UnconditionalECPP.p521_q_twist_prime`). -/
theorem p521_twist_embedding_degree_ge_2_93_unconditional :
    p521_q_twist - 1 =
      2 * 3 * 2389 * 377593 * p521_qtw_m1_q64 * BitcoinPQShrincsVsP521Floor.p521_qtw_m1_q365 ∧
    15457637284392651583967641739 ∣ orderOf (p521_p : ZMod p521_q_twist) ∧
    2 ^ 93 < orderOf (p521_p : ZMod p521_q_twist) :=
  p521_twist_embedding_degree_ge_2_93 p521_q_twist_prime

/-- **Unconditional Shoup–Maurer Generic Group Model `> 2^260` Query Floor on `NIST P-521`:**
Wired directly into `VCVio`'s `dlogExperiment_ofGeneric_le` with `p521_n_prime` discharged! -/
theorem p521_shoup_ggm_half_gt_2pow260
    {G : Type} [AddCommGroup G] [Module (ZMod p521_n) G] [DecidableEq G]
    (g : G) (hg : g ≠ 0)
    (A : OracleComp (genSpec (ZMod p521_n) groupSig) (ZMod p521_n))
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q)
    (hprob : (1 : ℝ≥0∞) / 2 ≤
      Pr{let b ← dlogExperiment g (DLogAdversary.ofGeneric (F := ZMod p521_n) (G := G) A)}[b = true]) :
    2 ^ 260 < q := by
  have hggm := dlogExperiment_ofGeneric_le (F := ZMod p521_n) (G := G) g hg A q hq
  rw [ZMod.card] at hggm
  have hle : (1 : ℝ≥0∞) / 2 ≤ (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / (p521_n : ℝ≥0∞) :=
    hprob.trans hggm
  have hN_pos : (p521_n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt p521_n_prime.pos)
  have hN_top : (p521_n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p521_n
  have hnat : p521_n ≤ 2 * ((q + 3).choose 2 + 1) := by
    have hmul : (p521_n : ℝ≥0∞) ≤ (2 : ℝ≥0∞) * (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) := by
      have h1 : (1 : ℝ≥0∞) / 2 * (2 * (p521_n : ℝ≥0∞)) ≤
          (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / (p521_n : ℝ≥0∞) * (2 * (p521_n : ℝ≥0∞)) :=
        mul_le_mul_left hle (2 * (p521_n : ℝ≥0∞))
      have hlhs : (1 : ℝ≥0∞) / 2 * (2 * (p521_n : ℝ≥0∞)) = (p521_n : ℝ≥0∞) := by
        rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul]
      have hrhs : (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / (p521_n : ℝ≥0∞) * (2 * (p521_n : ℝ≥0∞)) =
          (2 : ℝ≥0∞) * (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) := by
        rw [mul_comm (2 : ℝ≥0∞), ← mul_assoc, ENNReal.div_mul_cancel hN_pos hN_top, mul_comm]
      rw [hlhs, hrhs] at h1
      exact h1
    exact_mod_cast hmul
  have hchoose : 2 * (q + 3).choose 2 = (q + 3) * (q + 2) := by
    have h1 := Nat.choose_two_right (q + 3)
    have hmul2 : (q + 3) * (q + 2) / 2 * 2 = (q + 3) * (q + 2) := by
      apply Nat.div_mul_cancel
      exact (Nat.even_mul_pred_self (q + 3)).two_dvd
    calc 2 * (q + 3).choose 2
        = (q + 3) * (q + 3 - 1) / 2 * 2 := by rw [h1, mul_comm]
      _ = (q + 3) * (q + 2) := by simpa using hmul2
  have hquad : p521_n ≤ (q + 3) * (q + 2) + 2 := by omega
  by_contra hlt
  push Not at hlt
  have hmono : (q + 3) * (q + 2) + 2 ≤ (2 ^ 260 + 3) * (2 ^ 260 + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2
  have htoo_small : (2 ^ 260 + 3) * (2 ^ 260 + 2) + 2 < p521_n := by decide
  omega

/-- **Unconditional Auxiliary-Input Generic Group Model (`S · T²`) Precomputation Vise on `NIST P-521`:**
* Balanced dictionary (`S ≤ T`): `2^172 < T`,
* Fixed `2^64`-bit table (`S ≤ 2^64`): `2^226 < T`,
* Zero-advice (`S = 0`): `2^258 < T`. -/
theorem p521_ai_ggm_floors
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = p521_n)
    {S T : ℕ} (A : AIGenericAdversary p521_n L S T)
    (hprob : p521_n.factorial * p521_n ≤ 2 * aiTotalWinCount A) :
    (p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
    (S ≤ T → 2 ^ 172 < T) ∧
    (S ≤ 2 ^ 64 → 2 ^ 226 < T) ∧
    (S = 0 → 2 ^ 258 < T) := by
  have htr : p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2 := ai_ggm_half_tradeoff hcardL A hprob
  refine ⟨htr, ?_, ?_, ?_⟩
  · intro hST
    by_contra hlt; push Not at hlt
    have hcube : p521_n ≤ 24 * (T + 1) ^ 3 := by
      calc p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2 := htr
        _ ≤ 24 * (T + 1) * (T + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 (by omega))
        _ = 24 * (T + 1) ^ 3 := by ring
    have hmono : 24 * (T + 1) ^ 3 ≤ 24 * (2 ^ 172 + 1) ^ 3 :=
      Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (by omega) 3)
    have hsmall : 24 * (2 ^ 172 + 1) ^ 3 < p521_n := by decide
    omega
  · intro hS64
    by_contra hlt; push Not at hlt
    have hmono : 24 * (S + 1) * (T + 1) ^ 2 ≤ 24 * (2 ^ 64 + 1) * (2 ^ 226 + 1) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 24 (by omega)) (Nat.pow_le_pow_left (by omega) 2)
    have hsmall : 24 * (2 ^ 64 + 1) * (2 ^ 226 + 1) ^ 2 < p521_n := by decide
    omega
  · intro hS0; subst hS0
    by_contra hlt; push Not at hlt
    have hmono : 24 * (0 + 1) * (T + 1) ^ 2 ≤ 24 * 1 * (2 ^ 258 + 1) ^ 2 :=
      Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (by omega) 2)
    have hsmall : 24 * 1 * (2 ^ 258 + 1) ^ 2 < p521_n := by decide
    omega

/-- **Unconditional Pointcheval–Stern Schnorr EUF-CMA & `+265`-Bit / `+137`-Bit Fiat–Shamir
Soundness Jump on `NIST P-521`:** Zero primality hypotheses! -/
theorem p521_schnorr_euf_cma_and_soundness_jump
    {G : Type} [AddCommGroup G] [Module (ZMod p521_n) G]
    [Fintype G] [DecidableEq G] [SampleableType G]
    (g : G) (hg : Function.Bijective (fun x : ZMod p521_n => x • g))
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (Schnorr.signature (ZMod p521_n) G g M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := ZMod p521_n)
      (S' := G × ZMod p521_n) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := G) (Chal := ZMod p521_n) M) adv -
      ((qS : ENNReal) * (qS + qH) * ((p521_n : ℝ≥0∞)⁻¹))
    (eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod p521_n)) ≤
      Pr{let x ← dlogExperiment g (Schnorr.dlogReduction (ZMod p521_n) G g M adv qH)}[x = true]) ∧
    (2 ^ 265 * Secp256k1.n < p521_n) ∧
    (2 ^ 137 * roasbeefTwistOptB11.n < p521_n) := by
  refine ⟨?_, by decide, by decide⟩
  have h := Schnorr.signature_euf_cma (F := ZMod p521_n) (G := G) g hg M adv qS qH hQ
  simpa [ZMod.card] using h

/-- **CAPSTONE 2 — Unified Zero-Hypothesis `NIST P-521` Seven-Shield Semaev PC Cryptographic Fortress
(`nist_p521_seven_shield_semaev_pc_fortress`):**
Unifies Ben Carman's PR #1–#5 (`BitcoinPQShrincsVsP521Floor`, `P521UnconditionalECPP`,
`P521UnconditionalWeil`, `SemaevS3S4Identities`, `SemaevPCGroebnerFloor`) with unconditional AI-GGM
into a single zero-hypothesis 7-shield capstone (accompanied by companion theorems
`p521_shoup_ggm_half_gt_2pow260` for Shoup–Maurer GGM `> 2^260`,
`p521_schnorr_euf_cma_and_soundness_jump` for the Pointcheval–Stern Schnorr EUF-CMA reduction,
and Ben Carman's `BitcoinPQShrincsVsP521Floor` for canonical `(p+1)/4` roots, RFC 9380 `Z = -4`
minimality, and state-separated BBBV oracle-model query lower bounds):
1. **Shield 1 (All 6 Unconditional Primes, Cofactor-1 Group Order `#E = p521_n`, Non-Anomalous /
   Hasse Window, `drand48` Seed Provenance, & Squarefree CM Discriminant `f = 1`).**
2. **Shield 2 (Exact Unconditional 519-Bit MOV, 520-Bit Doubling, 458-Bit Twist MOV, `2` Primitive
   Root mod `q_twist`, & `2^460 < q_twist`).**
3. **Shield 3 (Unconditional Sharp Weil Additive Exponential-Sum Bounds `≤ 4√p` / `≤ 3√p`).**
4. **Shield 4 (Unconditional Auxiliary-Input `S · T²` Precomputation Vise `2^172 / 2^226 / 2^258`
   & `+265`-Bit / `+137`-Bit Group-Order Soundness Jumps).**
5. **Shield 5 (Exact Semaev `S₃` Constructive Waring Rank-5 Decomposition & `S₄` Perfect-Square
   Leading Coefficient / Discriminant on Literal `P-521`).**
6. **Shield 6 (Unconditional Radix-2 Direct Dynamic PC Lockout on Semaev `S₃` (`k = 174`, `D ≥ 90`,
   dense Macaulay layer count `C(348, 90) > 2^282`, sparse PC size `≥ 482,106,187,488,880,783 ≥ 4.82 × 10^{17}`)
   & `S₄` (`k = 130`, `D ≥ 75`, dense Macaulay layer count `C(390, 75) > 2^271`, sparse PC size
   `≥ 1,477,294,451,229,287,448,576 ≥ 1.47 × 10^{21}`) + Free-Oracle Index-Calculus Floor).**
7. **Shield 7 (Honest Quantum Scaling Comparison: Ideal 2D Coset-QFT Shor Single-Shot Recovery
   Expression `(p521_n - 1) / p521_n > 1 - 2^{-520}`, `4,719` Logical Qubits, `500 · 521³ < 2^{37}`
   Toffolis, and numerical comparisons against `2^{63}` / `2^{127}`; the underlying `SHRINCS` /
   `SHA-256` BBBV oracle-model query lower bounds live in `BitcoinPQShrincsVsP521Floor` under an
   explicit state-separation hypothesis).** -/
theorem nist_p521_seven_shield_semaev_pc_fortress :
    -- Shield 1: 6 unconditional primes + cofactor-1 + non-anomalous/Hasse + drand48 seed + squarefree CM
    ((Nat.Prime p521_p ∧ Nat.Prime p521_n ∧ Nat.Prime p521_q_twist ∧
      Nat.Prime p521_nm1_p391 ∧ Nat.Prime P521UnconditionalECPP.p521_qtw_m1_q365 ∧
      Nat.Prime P521UnconditionalECPP.p521_cm_q277) ∧
     (addOrderOf p521_G = p521_n ∧ Fintype.card p521_affCurve.Point = p521_n) ∧
     (p521_n ≠ p521_p ∧ p521_trace ≠ 0 ∧ p521_trace ≠ 1 ∧ p521_trace ^ 2 < 4 * (p521_p : ℤ)) ∧
     (drand48BytesNat 20 (drand48Step^[20 * 1135] (871002724 * 2 ^ 16 + 0x330E)) 0 = p521_seed_bytes_nat) ∧
     Squarefree (4 * p521_p - (p521_p + 1 - p521_n) ^ 2)) ∧
    -- Shield 2: Exact unconditional MOV, doubling, twist MOV, primitive root, and 461-bit twist prime
    ((orderOf (p521_p : ZMod p521_n) = (p521_n - 1) / 4 ∧ 2 ^ 518 < orderOf (p521_p : ZMod p521_n)) ∧
     (orderOf (2 : ZMod p521_n) = (p521_n - 1) / 2 ∧ 2 ^ 519 < orderOf (2 : ZMod p521_n)) ∧
     (orderOf (p521_p : ZMod p521_q_twist) = (p521_q_twist - 1) / 6 ∧
      2 ^ 457 < orderOf (p521_p : ZMod p521_q_twist)) ∧
     orderOf (2 : ZMod p521_q_twist) = p521_q_twist - 1 ∧
     2 ^ 460 < p521_q_twist) ∧
    -- Shield 3: Unconditional sharp Weil additive exponential-sum bound on literal P-521
    (∀ (ξ η : ZMod p521_p), ξ ≠ 0 ∨ η ≠ 0 →
      ‖∑ k ∈ (Finset.univ : Finset (ZMod p521_n)).erase 0,
          Complex.exp (2 * Real.pi * Complex.I *
            ((ξ * affPointX (k.val • p521_G) + η * affPointY (k.val • p521_G)).val : ℂ) /
            (p521_p : ℂ))‖ ≤
        if η ≠ 0 then 4 * Real.sqrt (p521_p : ℝ) else 3 * Real.sqrt (p521_p : ℝ)) ∧
    -- Shield 4: Unconditional AI-GGM S · T^2 vise + Fiat-Shamir soundness jumps
    ((∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = p521_n →
        ∀ (S T : ℕ) (A : AIGenericAdversary p521_n L S T),
          p521_n.factorial * p521_n ≤ 2 * aiTotalWinCount A →
          (p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
          (S ≤ T → 2 ^ 172 < T) ∧ (S ≤ 2 ^ 64 → 2 ^ 226 < T) ∧ (S = 0 → 2 ^ 258 < T)) ∧
     2 ^ 265 * Secp256k1.n < p521_n ∧
     2 ^ 137 * roasbeefTwistOptB11.n < p521_n) ∧
    -- Shield 5: Semaev S_3 Waring rank-5 decomposition & S_4 perfect-square lc / discriminant
    ((∀ x₁ x₂ x₃ : ZMod p521_p,
        semaevS3 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₃ =
          ∑ m : Fin 5,
            (p521S3Weight m : ZMod p521_p) *
              ((x₁ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
              ((x₂ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
              ((x₃ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3))) ∧
     (∀ x₁ x₂ x₄ : ZMod p521_p,
        (semaevS4Coeffs (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄).1 =
          semaevS3 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄ ^ 2 ∧
        let (c₄, c₃, c₂, c₁, c₀) :=
          semaevS4Coeffs (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄
        let θ₁ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄
        let θ₂ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₄ x₂
        let θ₃ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₂ x₄ x₁
        quarticDisc c₄ c₃ c₂ c₁ c₀ = ((θ₁ - θ₂) * (θ₂ - θ₃) * (θ₃ - θ₁)) ^ 2)) ∧
    -- Shield 6: Unconditional Semaev S_3 (k=174) & S_4 (k=130) Dynamic PC + Macaulay + Free-Oracle IC floor
    ((2 ^ 282 < Nat.choose 348 90 ∧ 2 ^ 271 < Nat.choose 390 75) ∧
     (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 174), Fin 2 → ZMod p521_p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ : ZMod p521_p) (w : ∀ _ : Fin 2, Fin 174 → ZMod p521_p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 2) (_ : Fin 174), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS3 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 174) hB2 rem 89 P (mBoxOne (k := fun _ => 174) hB2) ∧
       ∀ L, PCStep (k := fun _ => 174) hB2 rem P L → mBoxOne (k := fun _ => 174) hB2 ∈ L →
         482106187488880783 ≤ proofMonomialSize L) ∧
     (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 130), Fin 2 → ZMod p521_p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ c₂ : ZMod p521_p) (w : ∀ _ : Fin 3, Fin 130 → ZMod p521_p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 3) (_ : Fin 130), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS4 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
         (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 130) hB2 rem 74 P (mBoxOne (k := fun _ => 130) hB2) ∧
       ∀ L, PCStep (k := fun _ => 130) hB2 rem P L → mBoxOne (k := fun _ => 130) hB2 ∈ L →
         1477294451229287448576 ≤ proofMonomialSize L) ∧
     (∀ (F W₂ W₃ : ℕ), 0 < F →
       2 * p521_n ≤ F * (W₂ - F ^ 2) → F ^ 2 ≤ W₂ →
       6 * p521_n ≤ F ^ 2 * (W₃ - F ^ 2) → F ^ 2 ≤ W₃ →
       27 * p521_n ^ 2 ≤ W₂ ^ 3 ∧ 24 * p521_n ≤ W₃ ^ 2)) ∧
    -- Shield 7: Honest Quantum Scaling — Ideal 2D coset-QFT Shor recovery & Toffoli/qubit comparisons vs. 2^63/2^127
    ((∀ k r : ZMod p521_n,
        ∑ c ∈ Finset.univ.filter (fun c : ZMod p521_n => c ≠ 0),
          ‖shorCosetQft2D p521_n k r c (c * k)‖ ^ 2 = ((p521_n : ℝ) - 1) / (p521_n : ℝ)) ∧
     1 - (1 : ℝ) / (2 ^ 520 : ℝ) < ((p521_n : ℝ) - 1) / (p521_n : ℝ) ∧
     rnslLogicalQubits 521 10 = 4719 ∧
     500 * 521 ^ 3 < 2 ^ 37 ∧
     2 ^ 26 * (500 * 521 ^ 3) < 2 ^ 63 ∧
     2 ^ 90 * (500 * 521 ^ 3) < 2 ^ 127) := by
  have hpc := secp256k1_and_p521_semaev_pc_and_macaulay_floors
  have hshor := shor_p521_vs_secp256k1_scaling
  refine ⟨⟨⟨p521_p_prime, p521_n_prime, p521_q_twist_prime,
            p521_nm1_p391_prime, p521_qtw_m1_q365_prime, p521_cm_q277_prime⟩,
           ⟨p521_addOrderOf_G, p521_fintype_card_eq_n⟩,
           p521_non_anomalous_and_hasse,
           p521_drand48_seed_provenance,
           p521_cm_disc_squarefree⟩,
          ⟨p521_embedding_degree_exact,
           p521_doubling_order_exact,
           p521_twist_embedding_degree_exact,
           p521_twist_two_primitive_root,
           p521_twist_audit.2.2.2.2.2.1⟩,
          fun ξ η hξη => p521_expSum_sharp_weil hξη,
          ⟨fun _ _ _ hcard _ _ A hprob => p521_ai_ggm_floors hcard A hprob,
           by decide, by decide⟩,
          ⟨p521_semaevS3_waring_rank_le_5,
           fun x₁ x₂ x₄ =>
             ⟨semaevS4_lc_eq_sq (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄,
              semaevS4_disc_is_perfect_square (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄⟩⟩,
          ⟨⟨hpc.1.2.2.1, hpc.1.2.2.2⟩,
           hpc.2.2.2.1,
           hpc.2.2.2.2,
           fun F W₂ W₃ hF hW2 hW2ge hW3 hW3ge =>
             indexCalculus_freeOracle_m2_m3_floor p521_n F W₂ W₃ hF hW2 hW2ge hW3 hW3ge⟩,
          ⟨fun k r => shor_single_shot_success_prob p521_n k r,
           shor_secp256k1_and_p521_single_shot_prob.2,
           hshor.2.2.2.2.2.1,
           hshor.2.2.2.2.2.2.1,
           hshor.2.2.2.2.2.2.2.1,
           hshor.2.2.2.2.2.2.2.2⟩⟩

/-! ## Section 7: Cross-Curve Unconditional Security Ladder (`secp256k1 → secp384k1 → NIST P-521`) -/

/-- **CAPSTONE 3 — Grand Unconditional Classical-Security Numeric Ladder (`secp256k1 → roasbeefTwistOptB11 → NIST P-521`):**
Side-by-side 100% zero-hypothesis summary of all three curves' 9 certified core primes (field, group
order, and quadratic-twist prime), strict group-order & quadratic-twist jumps, individual dense
Macaulay binomial lower bounds (`C(170,46) > 2^139`, `C(256,67) > 2^208`, `C(348,90) > 2^282`,
`C(192,42) > 2^141`, `C(288,58) > 2^204`, `C(390,75) > 2^271`), and strict ordering of the certified
numerical sparse PC monomial-size thresholds (`S₃`: `1,979,791,181 < 17,046,077,302,411 <
482,106,187,488,880,783`; `S₄`: `123,121,431,443,729,940 < 26,981,184,434,653,034,496 <
1,477,294,451,229,287,448,576`). The direct dynamic PC refutation predicates themselves are proved
in `SemaevPCGroebnerFloor`, `all_secp384k1_semaev_pc_and_macaulay_floors`, and the two fortress
capstones above. -/
theorem secp256k1_secp384k1_p521_unconditional_ladder :
    -- 1. All 9 core primes (p, n, q_twist for all 3 curves) unconditionally certified prime:
    (Nat.Prime Secp256k1.p ∧ Nat.Prime Secp256k1.n ∧ Nat.Prime secp256k1_q_twist ∧
     Nat.Prime roasbeefTwistOptB11.p ∧ Nat.Prime roasbeefTwistOptB11.n ∧ Nat.Prime qTwRoasbeefTwistOpt ∧
     Nat.Prime p521_p ∧ Nat.Prime p521_n ∧ Nat.Prime p521_q_twist) ∧
    -- 2. Strict group-order & quadratic-twist prime ladders:
    (2 ^ 127 * Secp256k1.n < roasbeefTwistOptB11.n ∧
     2 ^ 137 * roasbeefTwistOptB11.n < p521_n ∧
     2 ^ 163 * secp256k1_q_twist < qTwRoasbeefTwistOpt ∧
     2 ^ 77 * qTwRoasbeefTwistOpt < p521_q_twist) ∧
    -- 3. Individual dense Semaev S_3 & S_4 Macaulay layer binomial lower bounds (exceeding 2^139/2^208/2^282 and 2^141/2^204/2^271):
    (2 ^ 139 < Nat.choose 170 46 ∧
     2 ^ 208 < Nat.choose 256 67 ∧
     2 ^ 282 < Nat.choose 348 90 ∧
     2 ^ 141 < Nat.choose 192 42 ∧
     2 ^ 204 < Nat.choose 288 58 ∧
     2 ^ 271 < Nat.choose 390 75) ∧
    -- 4. Strict ordering of the certified numerical sparse PC monomial-size thresholds (S_3 and S_4):
    ((1979791181 : ℕ) < 17046077302411 ∧
     (17046077302411 : ℕ) < 482106187488880783 ∧
     (123121431443729940 : ℕ) < 26981184434653034496 ∧
     (26981184434653034496 : ℕ) < 1477294451229287448576) := by
  have hpc := secp256k1_and_p521_semaev_pc_and_macaulay_floors.1
  have h384 := secp384k1_macaulay_and_sparse_arithmetic
  exact ⟨⟨Secp256k1.p_prime, Secp256k1.n_prime, secp256k1_q_twist_prime,
          roasbeefTwistOptB11_p_prime, roasbeefTwistOptB11_n_prime, qTwRoasbeefTwistOpt_prime,
          p521_p_prime, p521_n_prime, p521_q_twist_prime⟩,
         ⟨by decide, by decide, by decide, by decide⟩,
         ⟨hpc.1, h384.1, hpc.2.2.1, hpc.2.1, h384.2.1, hpc.2.2.2⟩,
         ⟨by decide, by decide, by decide, by decide⟩⟩

end RhoFloor.Frontier.Track29
