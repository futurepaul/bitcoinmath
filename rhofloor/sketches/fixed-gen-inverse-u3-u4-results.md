# Sketch 53 Full Telemetry, Exact Verifier Certificates, Mathematical Proofs & Lean 4 Audit — Universal Inverse-Map `U³` Subcover Exclusion (`b = 0` Dichotomy) & Single-Fixed-$G$ Forward `U⁴`/`U⁵` Floors

> **Reproducibility Manifest (Local Linux — Zero Colab Sessions, Zero `.so`/`__pycache__` Artifacts):**
> ```bash
> python3 sketches/colab-fixed-gen-inverse-u3-u4/exp1_inverse_u3_subcover_audit.py     # 198.95s (N_red certs, b=0 counterexample, 4,904 smooth triples / 191,384 fibers)
> python3 sketches/colab-fixed-gen-inverse-u3-u4/exp2_fixed_g_u4_ladder_and_weil.py    # 21.40s  (exact C FFT U^4 ladder p=43..577 + 3,349,968-tuple Weil audit)
> python3 sketches/colab-fixed-gen-inverse-u3-u4/exp3_fixed_g_u4_u5_crypto_bounds.py   # 2.58s   (merges compact results.json: 26.22 KB)
> # Pure-stdlib ZERO-FLOAT, ZERO-NUMPY exact verifier (28/28 exact certificates 100% PASS in < 1s):
> python3 sketches/colab-fixed-gen-inverse-u3-u4/verify_exact_witnesses.py sketches/colab-fixed-gen-inverse-u3-u4/results.json
> # Lean 4 verification (0 errors, 0 warnings, 0 sorry, 0 native_decide):
> LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.FixedGenInverseU3AndU4Floor
> ```
> - **Executive Synthesis:** [`53-fixed-gen-inverse-u3-galois-and-u4-ptf3.md`](53-fixed-gen-inverse-u3-galois-and-u4-ptf3.md)
> - **Compact Verified Telemetry Artifact:** [`colab-fixed-gen-inverse-u3-u4/results.json`](colab-fixed-gen-inverse-u3-u4/results.json) (`26.22 KB < 500 KB`)
> - **0-`sorry` Lean 4 Promotion:** [`RhoFloor/FixedGenInverseU3AndU4Floor.lean`](../RhoFloor/FixedGenInverseU3AndU4Floor.lean)

---

## 1. Experiment 1 — Universal Inverse-Map Fixed-$G$ `U³` Subcover Exclusion & Genuine $b = 0$ Counterexample

### 1.1 Exact Centered `N_red(t)` Factorization, `N_red ≠ Square`, & Mult-`< 5` Resultants

Setting $t = x + \frac{h_1 + h_2}{2}$, $A = \frac{h_1 + h_2}{2}$, $B = \frac{h_2 - h_1}{2}$, $S = A^2 + B^2$, $P = A^2 B^2$:
$$N_{\mathrm{diff}}(t) = A^4 B^4 (A^2 - B^2)^2 \cdot N_{\mathrm{red}}(t; S, P, a, b),$$
where:
$$N_{\mathrm{red}}(t) = -3 t^8 + (4S - 16a) t^6 - 60 b t^5 + (-6P + 8Sa + 10a^2) t^4 + (8S - 8a) b t^3 + (4Sa^2 + 8a^3 + 24b^2) t^2 + (12P + 8Sa + 4a^2) b t + \bigl((P - a^2)^2 + 4(S + 2a)b^2\bigr).$$

| Exact Algebraic Certificate | Certified Identity / Value | Prime Threshold / Coprimality |
|---|---|---|
| Centered linear cancel | $B^2(f(t-A)+f(t+A)) - A^2(f(t-B)+f(t+B)) = 2(B^2-A^2)f(t)$ | ALL rings (`centered_shift_linear_cancel`) |
| `N_red(t) ≠ square` ($a = 0$) | Exact obstruction $324 b^2 = 2^2 \cdot 3^4 b^2 \ne 0$ (constant-term $108 b^2$) | ALL $p \ge 5, b \ne 0$ (`N_red_not_square_of_b_ne_zero`) |
| `N_red(t) ≠ square` (general $a$) | Exact residual $-\frac{567}{16} a^4 = -\frac{3^4 \cdot 7}{2^4} a^4 \ne 0$ | ALL $p \ge 11, b \ne 0$ (`N_red_not_square_of_b_ne_zero`) |
| `N_red(t)` mult-`< 5` ($a = 0$) | Exact integer gcd $1{,}029{,}809{,}601{,}773{,}568 = 2^{23} \cdot 3^{13} \cdot 7 \cdot 11$ (Lean 4 Bézout: $2^{11} \cdot 3^7 \cdot 7 \cdot 11$) | ALL $p \ge 13$ (`N_red_no_mult5_a0_of_ge_13`) |
| `N_red(t)` mult-`< 5` (general $a$) | Exact resultant $2^{122} \cdot 3^{55} \cdot 5^3 \cdot 457 \cdot 3699256675890051943275286011566655452321051$ | `secp256k1`, `P-256`, `P-384`, `P-521` ALL coprime (`crypto_primes_coprime_mult5_resultant`); even $p = 457$ witness $(a=426, b=351, S=240, P=282)$ has $A^2 = 426, B^2 = 271$ both NQRs (not $\mathbb{F}_{457}$-realizable!) |

### 1.2 Live Certification of the Genuine $b = 0$ Imprimitive Counterexample on $\mathbb{F}_{97}$

On $E : y^2 = x^3 - x$ ($a = -1, b = 0$) over $\mathbb{F}_{97}$ (`h₁ = 1`), BOTH $h_2 = 3$ and $h_2 = 94 \equiv -3$ exhibit exact `S₁₆ ≀ C₂` imprimitivity (because $\sqrt{\delta_3^*(x_Q)} \in K(C_{h_1, h_2})$ via `kummer_2isogeny_b0_counterexample_square`):
- **All `8` tested QR $x_Q$ fibers:** `max cycle length = 16 ≤ 16`! Samples: `x_Q = 2 → [5, 11, 16]`, `x_Q = 6 → [1, 1, 3, 3, 7, 8, 9]`, `x_Q = 32 → [2, 4, 7, 7, 12]`, `x_Q = 48 → [2, 14, 16]`.
- **All `18` tested NQR $x_Q$ fibers:** **100% EVEN cycles ONLY**! Samples: `x_Q = 13 → [2, 4, 26]`, `x_Q = 15 → [2, 4, 8, 8, 10]`, `x_Q = 19 → [2, 2, 6, 22]`, `x_Q = 21 → [6, 26]`.
- **Full `94`-shift scan at $p = 97$ (`h₂ ∈ {2, …, 95}`):**
  - `b0_am1` (`y² = x³ - x`): `imprimitive_suspects = [3, 94]` (EXACTLY the 2 shifts predicted by our theorem!).
  - `secp_a0_b7` (`y² = x³ + 7`): **`imprimitive_suspects = []` (`0 / 94`)**.
  - `am3_b13` (`y² = x³ - 3x + 13`): **`imprimitive_suspects = []` (`0 / 94`)**.

### 1.3 Exhaustive Smooth Finite-Fiber Ramification Ceiling Audit (`4,904` Triples, `191,384` Fibers!)

By `delta3_ramified_subcover_forces_finite_ram_ge8`, any remaining degree-`b ∈ {2, 4}` subcover on a $b \ne 0$ curve forces a finite fiber $Q_0 \in E \setminus \{O\}$ with $\sum_{P \in \delta_3^{-1}(Q_0)} (e_P - 1) \ge 8$ ($\ge 16$ for $b = 2$):

| Prime `p` | Smooth `(a ∈ {0, -3}, b ≠ 0, h₂)` Triples | Imprimitive Suspects | Non-2-Torsion Fibers Checked | Max Non-2-Torsion Ram (`< 8`?) | Max Witness `(a, b, h₂, x_Q)` | 2-Torsion Fibers Checked | Max 2-Torsion `δ₃` Ram (`< 8`?) |
|---:|---:|---:|---:|---:|---|---:|---:|
| `31` | `1,624` | **`0`** | `48,776` | **`6 < 8`** | `(0, 2, 9, 26)` | `1,568` | **`2 < 8`** (`(0, 1, 11, 6)`) |
| `43` | `3,280` | **`0`** | `137,840` | **`6 < 8`** | `(40, 15, 15, 8)` | `3,200` | **`2 < 8`** (`(0, 1, 10, 37)`) |
| **Total** | **`4,904`** | **`0`** | **`186,616`** | **`6 < 8`** | — | **`4,768`** | **`2 < 8`** |

---

## 2. Experiment 2 — Exact Single-Fixed-$G$ Forward `U⁴` Ladder (`p = 43 → 577`) & `3.35M`-Tuple 1D Weil Audit

### 2.1 Exact OpenMP C Radix-2 FFT Fixed-$G$ `U⁴` Norms vs. Even-Oracle Split Floors & `Smart_Phi_CubicMix`

Why the exact split between $(4/n)^{1/16}$ (complex characters) and $(5/n)^{1/16}$ (real $\pm 1$ even/odd observables)?
- Every 1D observable on $\mathbb{Z}/n\mathbb{Z}$ has the $4$ hyperplane diagonals $h_1 = 0 \lor h_2 = 0 \lor h_3 = 0 \lor h_4 = 0$ contributing $4/n$ to $\|f\|_{U^4}^{16}$.
- For **complex** even functions ($e_p(\xi x(kG))$), $f(-k) = f(k)$ gives NO extra global diagonal because the 8 $+1$-vertices and 8 $-1$-vertices of the 4-cube are conjugate-paired (`|∑_k f(k) conj(f(-k))| ≠ n` for complex $f$!). Hence $\|e_p(\xi x)\|_{U^4} \approx (4/n)^{1/16}$!
- For **real** even/odd $\pm 1$ functions ($\chi(x), \chi(y), \mathrm{lsb}(x), y \bmod 2$), $f(-k) = \pm f(k) = \pm \overline{f(k)}$, so at the exact reflection center $k_* = -(h_1 + h_2 + h_3 + h_4)/2$, ALL 8 opposite pairs in the 4-cube cancel to $+1$ across ALL $n^4$ tuples, adding an extra $+1/n$ and pinning the floor at **$(5/n)^{1/16}$**!

| `p` | `n` (`secp`) | `n` (`a=-3`) | Complex Floor `(4/n)^{1/16}` | Real Floor `(5/n)^{1/16}` | `secp` `ep_x` | `secp` `chi_x` | `secp` `lsb_x` | `secp` `y%2` | `a=-3` `chi_x` | `a=-3` `lsb_x` | **`SmartCubicMix` `ep / lsb`** |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `43` | `31` | `37` | `0.8799` | `0.8922` | `0.8635` | `0.8701` | `0.8736` | `0.8697` | `0.8386` | `0.8783` | `1.0000 / 0.8595` |
| `67` | `79` | `71` | `0.8299` | `0.8416` | `0.8235` | `0.8344` | `0.8344` | `0.8342` | `0.8388` | `0.8398` | `1.0000 / 0.8395` |
| `79` | `67` | `83` | `0.8385` | `0.8503` | `0.8315` | `0.8453` | `0.8414` | `0.8420` | `0.8317` | `0.8318` | `1.0000 / 0.8331` |
| `97` | `79` | `107` | `0.8299` | `0.8416` | `0.8243` | `0.8371` | `0.8333` | `0.8330` | `0.8126` | `0.8217` | `1.0000 / 0.8201` |
| `211` | `199` | `197` | `0.7833` | `0.7943` | `0.7811` | `0.7922` | `0.7915` | `0.7922` | `0.7884` | `0.7927` | `1.0000 / 0.7818` |
| `349` | `313` | `353` | `0.7615` | `0.7722` | `0.7600` | `0.7708` | `0.7705` | `0.7705` | `0.7626` | `0.7650` | `1.0000 / 0.7691` |
| **`577`** | **`613`** | **`617`** | **`0.7302`** | **`0.7404`** | **`0.7294`** | **`0.7396`** | **`0.7397`** | **`0.7396`** | **`0.7380`** | **`0.7394`** | **`1.0000 / 0.7436`** |

**Log-Log Decay Slopes (`p = 43 → 577`):** `secp ep_x = -0.0572`, `chi_x = -0.0561`, `lsb_x = -0.0563`, `y_mod2 = -0.0553`, `a=-3 lsb_x = -0.0601` (approaching theoretical oracle slope `-0.0625 = -1/16`, well steeper than proved 1D Weil worst-case slope `-0.03125 = -1/32`!), while `Smart_Phi_CubicMix` `ep` sits flat at **`0.0000`** (`1.0000` identically!).

### 2.2 OpenMP C `3,349,968`-Tuple 1D Weil Audit (`0` Violations!)

| `p` | Scan Mode | 4-Tuples (`secp` / `a=-3`) | `secp` `ep_x/√p` (`≤ 48`) | `secp` `ep_y/√p` (`≤ 64`) | `secp` `chi_x/√p` (`≤ 34`) | `secp` `chi_y/√p` (`≤ 66`) | `a=-3` `ep_x/√p` | `a=-3` `chi_x/√p` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `43` | `EXHAUSTIVE_ALL` | `810,000 / 1,679,616` | `2.503` | `2.467` | `2.745` | `3.202` | `3.664` | `2.592` |
| `67` | `GRID_18^4` | `104,976 / 104,976` | `3.450` | `3.254` | `4.032` | `4.887` | `3.994` | `3.787` |
| `79` | `GRID_18^4` | `104,976 / 104,976` | `3.044` | `2.933` | `3.713` | `3.713` | `3.247` | `3.825` |
| `97` | `GRID_18^4` | `104,976 / 104,976` | `2.985` | `2.665` | `3.757` | `3.351` | `3.975` | `4.163` |
| `211` | `GRID_14^4` | `38,416 / 38,416` | `3.410` | `3.172` | `3.649` | `3.373` | `3.570` | `5.026` |
| `349` | `GRID_14^4` | `38,416 / 38,416` | `3.634` | `2.653` | `3.372` | `4.229` | `3.261` | `3.801` |
| `577` | `GRID_14^4` | `38,416 / 38,416` | `3.252` | `2.802` | `4.205` | `4.413` | `4.377` | `4.621` |

*(All `3,349,968` non-degenerate 4-tuples lie `6×–15×` inside our proved 1D Weil ceilings `48, 64, 34, 66`!)*

---

## 3. Experiment 3 — Complete Single-Fixed-$G$ `U⁴` & `U⁵` Cryptographic Bounds & Honest Inverse-Map `U⁴` Wall

1. **Exact `MAJ ∘ RealPTF₃` Muroga Crossovers (`s ≥ 2`):**
   - `chi(x)`: **`1,191` bits** (`1280b → s ≥ 6`, `1536b → s ≥ 798`)
   - Literal `lsb(x)`: **`1,455` bits** (`1536b → s ≥ 5`)
   - Literal `y mod 2`: **`1,456` bits** (`1536b → s ≥ 5`)
2. **Honest Inverse-Map `U⁴` Barrier:**
   - The 8-shift inverse-map curve $C_{h_1, h_2, h_3}$ has degree $2^8 = 256$ over $\mathbb{P}^1_x$ and genus $g(C_{h_1, h_2, h_3}) = 1345$ (Riemann–Hurwitz on $3 \times 8 = 24$ simple branch points $\times 128$ ramification + infinity!).
   - Under the optimal 4-way bit-split of a single public key $x = u + X_1 v + X_1 X_2 w + X_1 X_2 X_3 z$, BNS 1D Weil yields $O(p^{-1/224})$, giving only `521 / 224 = 2.33` raw bits on `NIST P-521` (swallowed by genus overhead!). This rigorously explains why **Forward-Map `U⁴` ($O(p^{-1/32})$, $g \le 17$)** is the decisive unconditional engine on Bitcoin curves.

---

## 4. Pure-Stdlib Zero-Float Exact Verifier Audit (`verify_exact_witnesses.py` — `28 / 28` PASS!)

```text
=== SUITE 1: Exact N(t) != Square & Mult < 5 Resultants (ZERO floats!) ===
  [PASS] N(t) != square general residual == -(567/16) a^4 = -(3^4*7/2^4) a^4
  [PASS] Exact integer N_diff == A^4 B^4 (A^2-B^2)^2 * N(t) witness #1
  [PASS] Exact integer N_diff == A^4 B^4 (A^2-B^2)^2 * N(t) witness #2
  [PASS] a=0 mult-5 gcd exact match (2^23 * 3^13 * 7 * 11)
  [PASS] secp256k1 & NIST P-521 coprime to exact mult-5 resultants

=== SUITE 2: Exact b=0 Imprimitive Counterexample y^2 = x^3 - x, (h1, h2) = (1, +-3) ===
  [PASS] Exact Kummer 2-isogeny square identities for y^2=x^3-x at h2=-3 AND h2=+3
  [PASS] F_97 counterexample h2_eq_plus3: QR max cycle=16<=16 & ALL NQR cycles even (Gal <= S_16 wr C_2)
  [PASS] F_97 counterexample h2_eq_minus3: QR max cycle=16<=16 & ALL NQR cycles even (Gal <= S_16 wr C_2)

=== SUITE 3: Independent Frobenius Primitivity Witnesses (Odd Cycle >= 17 + 32-Cycle) ===
  [PASS] secp_p97: exact (32,) at xQ=29 and odd cycle (1, 31) at xQ=12 => Gal = S_32
  [PASS] am3_p97: exact (32,) at xQ=4 and odd cycle (1, 31) at xQ=55 => Gal = S_32

=== SUITE 4: Exhaustive Exact k-Fold Group-Ring Non-Degeneracy (k = 4, 5) ===
  [PASS] k=4 group-ring prod(1-[h_j]) != 0 mod [2, 3, 7] for ALL 64 shifts on Z/5Z
  [PASS] k=4 group-ring prod(1-[h_j]) != 0 mod [2, 3, 5, 11] for ALL 216 shifts on Z/7Z
  [PASS] k=4 group-ring prod(1-[h_j]) != 0 mod [2, 3, 5, 13] for ALL 1000 shifts on Z/11Z
  [PASS] k=5 group-ring prod(1-[h_j]) != 0 mod [2, 3, 7] for ALL 256 shifts on Z/5Z
  [PASS] k=5 group-ring prod(1-[h_j]) != 0 mod [2, 3, 5, 11] for ALL 1296 shifts on Z/7Z

=== SUITE 5: Independent Exact Integer U^4 Verification at p = 43 (ZERO floats!) ===
  [PASS] Hensel lift phi(G) verified mod 43 (phi=8)
  [PASS] p=43 secp exact integer n^5 ||chi_x||_{U^4}^16
  [PASS] p=43 secp exact integer n^5 ||lsb_x||_{U^4}^16
  [PASS] p=43 secp exact integer n^5 ||y%2||_{U^4}^16
  [PASS] p=43 a=-3 exact integer n^5 ||chi_x||_{U^4}^16
  [PASS] p=43 a=-3 exact integer n^5 ||lsb_x||_{U^4}^16
  [PASS] p=43 Smart_Phi_CubicMix exact integer ||lsb||_{U^4}^16 > (3/5)^16

=== SUITE 6: Pure-Integer Certification of secp256k1 / P-384 / NIST P-521 U^4 & U^5 Floors ===
  [PASS] secp256k1 U^4 chi(x): pure-integer R >= 205 (NOF4 >= 8b, SYM o AND_3 >= 42,024)
  [PASS] secp256k1 U^5 chi(x): pure-integer R >= 14 (NOF5 >= 4b, SYM o AND_4 >= 195)
  [PASS] NIST P-384 U^4 chi(x): pure-integer R >= 3,285 (NOF4 >= 12b, SYM o AND_3 >= 10.79M)
  [PASS] NIST P-521 U^4 chi(x): pure-integer R >= 63,800 (NOF4 >= 16b, SYM o AND_3 >= 4.07B!)
  [PASS] NIST P-521 U^5 chi(x): pure-integer R >= 247 (NOF5 >= 8b, SYM o AND_4 >= 61,008!)
  [PASS] NIST P-521 U^4 literal lsb(x): pure-Fraction R >= 990 (NOF4 >= 10b, SYM o AND_3 >= 980,099!)

ALL 28 / 28 ZERO-FLOAT EXACT CERTIFICATES PASSED 100%!
```

---

## 5. Verbatim Lean 4 Build & 38-Theorem Axiom Audit (`RhoFloor/FixedGenInverseU3AndU4Floor.lean`)

- **Command:** `LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.FixedGenInverseU3AndU4Floor`
- **Result:** `Build completed successfully (6971 jobs).` — **`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` custom axioms!**
- **Banned-token scan** (`sorry|admit|axiom|native_decide|unsafe|implemented_by|extern` outside comments): `[]` (`0` hits).
- **Complete 38/38 Public Theorem/Lemma Axiom Audit (every theorem strictly `⊆ [propext, Classical.choice, Quot.sound]`):**
  - **Section 1 (Universal `k`-Fold Group-Ring Non-Degeneracy):**
    `sum_zmodDiff_eq_zero`, `zmodDiff_eq_zero_imp_eq_zero_of_sum_zero`, `group_ring_k_subset_diff_ne_zero_mod_prime`, `kCubeDiffCoeff_cast_eq_iterZModDiff`, `group_ring_k_cube_diff_ne_zero_mod_prime`
  - **Section 2 (Universal Inverse-Map `U³` Subcover Exclusion, `b = 0` Dichotomy, Jordan's Prime-Cycle Theorem & `A₃₂` Goursat):**
    `centered_shift_linear_cancel` (`[propext, Quot.sound]`), `N_diff_centered_factorization` (`[propext, Quot.sound]`), `N_red_not_square_of_b_ne_zero`, `N_red_no_mult5_a0_of_ge_13`, `kummer_2isogeny_b0_counterexample_square` (`[propext, Quot.sound]`), `kummer_2isogeny_impossible_of_b_ne_zero`, `alternatingGroup_le_of_isPreprimitive_of_prime_cycle_mem`, `s32_primitive_5cycle_contains_A32`, `a32_normals_transitive_goursat`, `perm32_5cycle_isBlock_card`, `perm32_odd_cycle_ge17_rules_out_blocks`, `delta3_infinity_partition_forces_unramified_at_O`, `delta3_ramified_subcover_forces_finite_ram_ge8`
  - **Section 3 (Single-Fixed-$G$ Forward `U⁴` & `U⁵` Algebraic + Analytic Engine & `Smart_Phi_CubicMix`):**
    `gowersU4Pow16_nonneg`, `gowersU4Pow16_eq_cubeSum`, `gowersU4_le_L8`, `box4NormPow16_nonneg`, `fixed_gen_forward_u4_eq_box4_additive`, `box4_cylinder_corr_le`, `maj_of_poly3_voters_lower_of_box4`, `sym_of_and3_gates_lower_of_box4`, `fixed_gen_forward_u4_weil_collapse`, `gowersU5Pow32_nonneg`, `gowersU5Pow32_eq_cubeSum`, `fixed_gen_forward_u5_weil_collapse`, `smart_cubicmix_u4_eq_one`
  - **Section 4 (Concrete Standardized Crypto Corollaries):**
    `crypto_primes_coprime_mult5_resultant` (`[propext]`), `secp256k1_forward_u4_floor`, `secp256k1_forward_u5_floor`, `p384_forward_u4_floor`, `p521_forward_u4_floor`, `p521_forward_u4_lsb_ramp_floor`, `p521_forward_u5_floor`.
