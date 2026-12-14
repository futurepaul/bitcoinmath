# Track 29 Proof Draft — Upgrades B7 + B8: Unconditional 384-Bit `secp384k1` ECPP Primality, Concrete Cofactor-1 Weil Bounds, & Zero-Hypothesis `secp384k1` / `NIST P-521` Seven-Shield Semaev PC Fortresses

This proof draft mirrors `rhofloor/RhoFloor/Frontier/Track29.lean` section-by-section.

---

## Section 1: Pocklington Base Primes & Multiplicative-Order Certification

### 1.1 Pocklington Tree (`32` Base / Intermediate Nodes + `2` Giant 1-Step Links)
Using `RhoFloor.Primality.pocklington_single` and `pocklington_prime`:
- If `1 < m`, `m - 1 < 2^{fuel}`, `F = ∏ q_i^{e_i} ∣ (m - 1)`, `m < F²`, every `q_i` is prime, `a^{m-1} ≡ 1 (mod m)`, and `gcd(a^{(m-1)/q_i} - 1, m) = 1` for every `q_i`, then `m` is prime.
- All 32 base/intermediate primes (`≤ 56` bits, including `1948091 ∣ roasbeefLeanCert384k1.n - 1`) reduce cleanly to 20 leaf primes `≤ 27,283` discharged by `norm_num`.

### 1.2 Exact Multiplicative-Order Criterion (`orderOf_eq_of_factorProd`)
Given `1 < m`, `0 < d < 2^{fuel}`, a complete prime-power list `qs` with `factorProd qs = d` and all `q ∈ qs` prime:
1. `powModFuel fuel a d m = 1` implies `(a : ZMod m)^d = 1`, hence `orderOf (a : ZMod m) ∣ d`.
2. For every prime `q ∣ d`, `v_q(orderOf a) < v_q(d)` would force `orderOf a ∣ d / q`, hence `(a : ZMod m)^{d/q} = 1`, contradicting `powModFuel fuel a (d / q) m ≠ 1` (with remainder `< m`).
3. Therefore `v_q(orderOf a) = v_q(d)` for all primes `q`, so `orderOf (a : ZMod m) = d`.

---

## Section 2: Upgrade B7 — Unconditional Primality of All 18 Giant `secp384k1` Primes

### 2.1 Goldwasser–Kilian ECPP Step (`RhoFloor.ECPP.ecpp_step_of_check`, Ben Carman)
For any odd `m` with `gcd(m, 6) = 1`, nonsingular curve `E: y² = x³ + ax + b (mod m)`, on-curve point `P = (px, py)`, and prime `q` with `4m < (q - 1)²`:
- Compute `Q = s • P` and `R = (q - 1) • Q` via denominator-accumulating Jacobian arithmetic `jacSMulC`.
- If `gcd(d₁, m) = gcd(Q_z, m) = gcd(d₂, m) = gcd(R_z, m) = 1` and `R = -Q` projectively, then modulo the smallest prime factor `r = m.minFac ≤ √m`, `Q` is a nonzero point of exact prime order `q` on `E(𝔽_r)`.
- By the elementary bound `#E(𝔽_r) ≤ 2r + 1`, this yields `q ≤ 2r + 1 ⇒ (q - 1)² ≤ 4r² ≤ 4m`, contradicting `4m < (q - 1)²`. Hence `m` is prime.

### 2.2 Three Algebraic Compressions Cutting Total ECPP Depth to 91 Unique Steps
1. **Literal-Curve 1-Step `c.n → c.p` Link (All 5 Curves):**
   Because every `secp384k1` candidate `c` is a prime-order `j = 0` curve `y² = x³ + c.b (mod c.p)` with order `c.n` satisfying `4 c.p < (c.n - 1)²` (`386` bits vs. `768` bits), exhibiting a single point `G = (px, py)` on `y² = x³ + c.b (mod c.p)` with `s = 1, q = c.n` reduces `Nat.Prime c.p` directly to `Nat.Prime c.n` in **1 step**:
   - `roasbeefTwistOptB11` (`b = 11`): `px = 2`
   - `callebtc384k1` (`b = 10`): `px = 4`
   - `roasbeefMain384k1` (`b = 7`): `px = 1`
   - `roasbeefSmallC384k1` (`b = 7`): `px = 1`
   - `roasbeefLeanCert384k1` (`b = 7`): `px = 1`
2. **1-Step Pocklington `q → c.n` for Both Completely-Factored Orders:**
   - `roasbeefTwistOptB11.n - 1 = 16 · 3 · 49 · q373_twistOpt` with `q373_twistOpt² > 2^{744} > n` (witness `a = 2`).
   - `roasbeefLeanCert384k1.n - 1 = 4 · 3 · 7 · 1571 · 15937 · 1948091 · q333_leanCert` with `q333_leanCert² > 2^{664} > n` (witness `a = 2`).
3. **Shared `D = -3` CM Tail on `roasbeefMain384k1`:**
   Because `n = N(π - 1)` and `E₃ = 3 · qTwRoasbeefMain = N(π + 1)` share the `D = -3` sextic-twist norm `N(π + ω²)` (differing only by a factor of `3` in the cofactor `s = 12584942076` vs. `s = 4194980692`), both `roasbeefMain384k1.n` and `qTwRoasbeefMain` reduce in 1 step to the exact same 351-bit prime `q_351 = 3130884986076790840231360322722204780776278184791658525226463131288350876856211344351096275013985327864083` (`ecpp_main_n_s1`).

### 2.3 Atkin–Morain CM-ECPP Chains (`h(D) ≤ 6`)
Each remaining prime (`q373_twistOpt`, `q333_leanCert`, `callebtc384k1.n`, `roasbeefMain384k1.n`, `roasbeefSmallC384k1.n`, all 5 `qTw*`, and `q_calle_E1`) descends via 7–10 Cornacchia/Hilbert-class-polynomial CM-ECPP steps (`D ∈ [-700, -3]`, `h(D) ≤ 6`) dropping `20–68` bits per step down to `< 56`-bit Pocklington bases. Every single step is verified unconditionally in Lean's kernel via `by decide`.

---

## Section 3: Concrete `j = 0` Jacobian Engine, Cofactor-1 `n < p` Hasse Closure, Exact MOV Orders, & Sharp Weil Bounds

### 3.1 Generic `a = 0` Jacobian Verification (`j0JacSMul`, `j0_nsmul_eq_zero_of_check`)
For any prime `p ≥ 5` and `b ≢ 0 (mod p)`:
- `Δ = -432 b² = -2⁴ · 3³ · b² ≠ 0` in `ZMod p` (`j0_curve_Δ_ne_zero`).
- The pure-`ℕ` Jacobian formulas `j0JacDbl` (`M = 3 X²`), `j0JacAdd`, and `j0JacSMulFuel` preserve `ECPP.JacRep` on `y² = x³ + b` over `ZMod p` (exact field identities verified by `field_simp; ring`).
- When `(j0JacSMul p 384 n (px, py, 1)).2.2 % p = 0`, `JacRep` forces `n • G = 0` in Mathlib's `WeierstrassCurve.Affine.Point`.

### 3.2 Cofactor-1 `n < p` Hasse Closure & Exact Bijection (All 5 Curves)
Plugging our unconditional `PrimeOrderJ0Curve` instances and concrete generators `G` (`G ≠ 0`, `c.n • G = 0`) into `Secp384k1CurveFloor.PrimeOrderJ0Curve.cofactor_one_of_point` and `curve_bijective_zmod` yields simultaneously for all five curves (even the four with `c.n < c.p`!):
`addOrderOf G = c.n`, `(AddSubgroup.zmultiples G).index = 1`, `#E(𝔽_p) = c.n`, `⟨G⟩ = ⊤`, and `Function.Bijective (fun x : ZMod c.n => x.val • G)`.

### 3.3 Exact 383-Bit MOV & Doubling Orders + Unconditional Cheon Immunity
- `roasbeefTwistOptB11_cheon_nm1_floor_unconditional` and `callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional` directly pass `q373_twistOpt_prime`.
- Applying `orderOf_eq_of_factorProd` to the completely factored orders yields:
  - `roasbeefTwistOptB11`: `orderOf(p mod n) = (n - 1) / 2 > 2^{382}`, `orderOf(2 mod n) = (n - 1) / 4 > 2^{381}`.
  - `roasbeefLeanCert384k1`: `orderOf(p mod n) = (n - 1) / 2 > 2^{382}`, `orderOf(2 mod n) = (n - 1) / 3 > 2^{382}`.

### 3.4 Unconditional Sharp Weil Exponential-Sum Bounds (All 5 Curves)
Because `c.curve` is definitionally `Track18.shortWeierstrass 0 (c.b : ZMod c.p)` and every candidate satisfies `p + 1 ≤ 2n` and `4p < (2n - (p + 1))²`, applying `Track18.cofactor_one_expSum_sharp_weil` to each certified `(p, n, G)` yields:
`‖∑_{k ∈ (ℤ/nℤ)\{0}} exp(2πi (ξ x(kG) + η y(kG)) / p)‖ ≤ (if η ≠ 0 then 4√p else 3√p)`
for all `(ξ, η) ≠ (0, 0)` across all five literal 384-bit `secp384k1` curves.

---

## Section 4: Upgrade B8 — Unconditional Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Dynamic PC / Gröbner-Basis Floors

Let `p > 200` be any prime (discharged unconditionally for all 5 `secp384k1` primes) and `b ∈ ZMod p`.
1. **Semaev `S₃` (`k = 128`, 2 blocks of 128 Boolean variables = `256` variables):**
   - `semaevS3_pc_degree_and_size_unconditional` (Ben Carman's PR #5) locks total-degree PC whenever `4 ≤ D` and `2(D - 4) + 3 ≤ 128`, i.e., **`D ≤ 66`** (`2·62 + 3 = 127 ≤ 128`), forcing `D_PC ≥ 67`, and locks multidegree PC at `(64, 64)` (`2·62 + 3 = 127 ≤ 128`).
   - Macaulay matrix width: `2^{208} · 67! < 256^{\underline{67}} ⇒ 2^{208} < C(256, 67)` (`log₂ ≈ 208.17 > 207 > 192`).
   - Unbounded-degree sparse PC monomial-size lower bound (optimal over all `(T, D)` at `T = 79, D = 25` via multidegree restriction `k - T = 49 ≥ 2(25 - 2) + 3 = 49`):
     `17,046,077,302,411 · 49^{\underline{26}} ≤ 128^{\underline{26}} ⇒ 17,046,077,302,411 ≤ proofMonomialSize L` (`> 2^{43}`).
2. **Semaev `S₄` (`k = 96`, 3 blocks of 96 Boolean variables = `288` variables):**
   - `semaevS4_pc_degree_and_size_unconditional` locks total-degree PC whenever `12 ≤ D` and `2(D - 12) + 5 ≤ 96`, i.e., **`D ≤ 57`** (`2·45 + 5 = 95 ≤ 96`), forcing `D_PC ≥ 58`, and locks multidegree PC at `(49, 49, 49)` (`2·45 + 5 = 95 ≤ 96`).
   - Macaulay matrix width: `2^{204} · 58! < 288^{\underline{58}} ⇒ 2^{204} < C(288, 58)` (`log₂ ≈ 204.62 > 192`).
   - Unbounded-degree sparse PC monomial-size lower bound (optimal over all `(T, D)` at `T = 91, D = 12` via total-degree Schur-concave restriction `k - T = 5 = 2(12 - 12) + 5`, `(D + 1) = 13 = 3·4 + 1`):
     `C(96, 91) = 61,124,064`, `C(92, 91) = 92`, `C(91, 91) = 1`, and
     `26,981,184,434,653,034,496 · 92² ≤ 61,124,064³ ⇒ 26,981,184,434,653,034,496 ≤ proofMonomialSize L` (`> 2^{64}`).

---

## Sections 5–7: Dual Zero-Hypothesis Seven-Shield Fortresses & Grand Ladder

1. **`roasbeefTwistOptB11_seven_shield_semaev_pc_fortress`:** Packages Shields 1–7 for `roasbeefTwistOptB11` with ZERO unproved primality, cofactor, or Fröberg hypotheses (alongside standalone unconditional Shoup GGM `> 2^{191}`, GLV-6 GGM `> 2^{190}`, AI-GGM `2^{126}/2^{157}/2^{189}`, and Schnorr EUF-CMA theorems).
2. **`nist_p521_seven_shield_semaev_pc_fortress`:** Discharges `p521_embedding_degree_ge_2_128` and `p521_twist_embedding_degree_ge_2_93`, proves unconditional `NIST P-521` Shoup GGM (`> 2^{260}`, from `(2^{260} + 3)(2^{260} + 2) + 2 < p521_n`), AI-GGM (`2^{172}/2^{226}/2^{258}`), and Schnorr EUF-CMA (`+265`-bit over `secp256k1`, `+137`-bit over `roasbeefTwistOptB11`), and unites all 5 of Ben Carman's PRs #1–#5 into a single 7-shield capstone (explicitly including Shield 7: unconditional Shor single-shot recovery `(p521_n - 1) / p521_n > 1 - 2^{-520}` vs. `SHRINCS` BBBV `2^{63}/2^{127}`).
3. **`secp256k1_secp384k1_p521_unconditional_ladder`:** Kernel-verifies the monotonic classical/algebraic ladder across all three curves (`9` core primes certified, group orders, quadratic-twist primes, Macaulay widths, and sparse PC monomial sizes).
