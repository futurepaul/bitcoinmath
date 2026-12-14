# Track 24 Brief: 100% Unconditional Full `G4` Twisted 2-Shift Genus-4 Weil Frontier on Smooth Elliptic Curves & Bitcoin's `secp256k1`

## 1. Executive Summary

Track 24 provides an elementary, zero-étale-cohomology Lean 4 formalization (zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`, zero `@[extern]`, zero `maxHeartbeats` overrides; file-level options `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536`, and `linter.concreteInstances false` at L43–L46; standard axioms `[propext, Classical.choice, Quot.sound]` only) of the **complete unconditional `G4` genus-4 2-shift Lang-twisted sharp Weil exponential-sum bounds** (Open Problem #5) on **all** smooth short Weierstrass elliptic curves $E : y^2 = H(x) = x^3 + ax + b$ over $\mathbb{F}_p$ ($p \ge 5$ prime, $\Delta = -16(4a^3 + 27b^2) \neq 0$, odd group order $n = |E(\mathbb{F}_p)|$, nonzero shift $c \in \mathbb{F}_p^\times$ with $H(X)H(X+c)$ squarefree), and unconditionally on **Satoshi's literal Bitcoin curve `secp256k1`** (`Secp256k1.G`, SEC 2 v2.0 / BIP 340) across **every** nonzero shift $c \in \mathbb{F}_p^\times$ and **every** character-frequency quintuple $(\alpha, \beta, \xi, \eta_1, \eta_2) \neq 0$.

For every prime $p \ge 5$, every smooth $E/\mathbb{F}_p$ of odd order $n = |E(\mathbb{F}_p)|$, every $c \in \mathbb{F}_p^\times$ with $H(X)H(X+c)$ squarefree (so $C_c : y_1^2 = H(x),\; y_2^2 = H(x+c)$ is a smooth genus-$4$ projective curve with two $\mathbb{F}_p$-rational points at infinity $\infty_+, \infty_-$), every pair of group characters $\chi_1, \chi_2 : E(\mathbb{F}_p) \to \mathbb{C}^\times$ (`AddChar E(𝔽_p) ℂ`), and every $(\xi, \eta_1, \eta_2) \in \mathbb{F}_p^3$, the $m$-th Frobenius-trace exponential sum over $C_c(\mathbb{F}_{p^m})$:
$$S_m(\chi_1, \chi_2; \xi, \eta_1, \eta_2) \;=\; \sum_{(x, y_1, y_2) \in C_{c,\mathrm{aff}}(\mathbb{F}_{p^m})} \chi_1\!\bigl(\mathrm{Tr}_m(x, y_1)\bigr)\,\chi_2\!\bigl(\mathrm{Tr}_m(x + c, y_2)\bigr)\,\psi_p\!\Bigl(\mathrm{Tr}_{\mathbb{F}_{p^m}/\mathbb{F}_p}\bigl(\xi x + \eta_1 y_1 + \eta_2 y_2\bigr)\Bigr)$$
satisfies unconditionally for **every** $m \ge 1$ (`smooth_elliptic_full_G4_sharp_weil_all_m`, `smooth_elliptic_full_G4_sharp_weil`):

1. **$\eta_1 \neq 0 \lor \eta_2 \neq 0$ (all $\chi_1, \chi_2$, all $m \ge 1$):**
   $$\bigl|S_m(\chi_1, \chi_2; \xi, \eta_1, \eta_2)\bigr| \le 14\,p^{m/2}, \qquad \bigl|S_1\bigr| \le 14\sqrt{p}.$$
2. **$\eta_1 = \eta_2 = 0,\; \xi \neq 0$ (all $\chi_1, \chi_2$, all $m \ge 1$):**
   $$\bigl|S_m(\chi_1, \chi_2; \xi, 0, 0)\bigr| \le 12\,p^{m/2}, \qquad \bigl|S_1\bigr| \le 12\sqrt{p}.$$
3. **$\xi = \eta_1 = \eta_2 = 0,\; \chi_1 \neq 1 \lor \chi_2 \neq 1$ (all $m \ge 1$):**
   $$\bigl|S_m(\chi_1, \chi_2; 0, 0, 0) + 2\bigr| \le 6\,p^{m/2}, \qquad \bigl|S_1\bigr| \le 6\sqrt{p} + 2.$$

Specializing to prime-order curves (`shortWeierstrass_primeOrder_full_G4_unconditional`) and wiring directly to Satoshi's literal Bitcoin generator `Secp256k1.G` (`secp256k1FixedGen`), Track 24 unconditionally discharges:
- **`secp256k1_full_G4_unconditional`:** `HasLangSheafGenus4Bound secp256k1FixedGen` (character-for-character identical to `RhoFloor/Frontier/Track6.lean`'s `HasLangSheafGenus4Bound` predicate!),
- **`secp256k1_direct_G4_sharp_weil`:** coordinate-free direct statement on `k • Secp256k1.G` for ALL $c \in \mathbb{F}_p^\times$ and ALL $(\alpha, \beta, \xi, \eta_1, \eta_2) \neq 0$,
- **`secp256k1_hasCcCosYWeilBound_unconditional`:** `secp256k1FixedGen.HasCcCosYWeilBound (7 / 2)` (via the universal bridge `hasCcCosYWeilBound_of_hasLangSheafGenus4Bound`, sharpening the earlier `12` constant by $24 / 7 \approx 3.43\times$).

Together with Track 21's unconditional full `E1` theorem, this eliminates the last remaining analytic Weil-sheaf hypothesis behind Track 6's `G4`-only (`signRank ≥ 73,800,000`, `THR_W ∘ RealLTF ≥ 5,650,000`, `THR_s ∘ THR ≥ 16`) and `G4 + E1` (`signRank ≥ 85,800,000`, `THR_W ∘ RealLTF ≥ 7,750,000`, `THR_s ∘ THR ≥ 17`, compressed keys `0x02`/`0x03`, and single-cosine `g_min` `signRank ≥ 132,300,000`) non-generic discrete-log circuit lower bounds on canonical Bitcoin `secp256k1`. (Track 24 intentionally remains standalone and does not import `Track6.lean` or `Track21.lean`.)

---

## 2. Exact Hypotheses, Scope, and Non-Overclaims

- **Characteristic restriction:** $p$ prime with $p \ge 5$ (so $2, 3 \neq 0$ in $\mathbb{F}_p$, ensuring the short Weierstrass equation $y^2 = x^3 + ax + b$ is smooth whenever $\Delta = -16(4a^3 + 27b^2) \neq 0$, the Klein-four quadratic extensions $y_1^2 = H_1(x), y_2^2 = H_2(x)$ are separable, and the Artin–Schreier pole orders $m_\pm \in \{1, 2, 3\}$ are all coprime to $p$).
- **Odd group order ($n = |E(\mathbb{F}_p)|$ odd):** Used explicitly in Stage 2 (Subsection 5B-4, `twoShift_doubleLang_untwisted_irred`) to guarantee geometric linear disjointness of the two Lang covers pulled back along $\pi_1, \pi_2 : C_c \to E$ (specifically, the Klein-four involution $\tau_1 : (y_1, y_2) \mapsto (-y_1, y_2)$ acts as $-1$ on $E_1$ and $+1$ on $E_2$, and for odd $n$ no nontrivial character of $E(\mathbb{F}_p)$ is $2$-torsion, giving exact degree $[F_X : F_c] = n^2$ over $\overline{\mathbb{F}}_p$). Odd prime order automatically holds for `secp256k1` ($n$ is a 256-bit prime $\ge 3$) and all prime-order cryptographic curves.
- **Disjoint roots / squarefreeness of $H(X)H(X+c)$:** The general theorem `smooth_elliptic_full_G4_sharp_weil` assumes `Squarefree (cubicPoly a b * TwoShiftRing.shiftedCubic a b c)`, ensuring $C_c$ is smooth of genus $4$ and `TwoShiftRing` is integrally closed (`IsDedekindDomain`). On `secp256k1`, `secp256k1_2shift_squarefree` proves this holds **globally for EVERY $c \neq 0$** by combining the universal $j = 0$ resultant identity `weierstrass_j0_shift_bezout_universal` ($c(c^6 + 27 b^2) \in (x^3 + b, (x+c)^3 + b)$) with kernel-verified modular exponentiation showing $(-1323)^{(p-1)/3} \not\equiv 1 \pmod{p}$ (`secp256k1_neg1323_not_cube`).
- **L-polynomial root upper bound vs. purity / exact degree:** Stage 1 proves upper bounds on the multiset size of reciprocal $L$-polynomial roots ($|R| \le 14$ when $\eta_1 \neq 0 \lor \eta_2 \neq 0$; $|R| \le 12$ when $\eta_1 = \eta_2 = 0, \xi \neq 0$; $|R| \le 6$ for $S_m + 2$ when $\xi = \eta_1 = \eta_2 = 0$ and $\chi_1 \neq 1 \lor \chi_2 \neq 1$), and Stage 2 proves $|\omega| \le \sqrt{p}$ for every $\omega \in R$ via Bombieri–Stepanov power-sum root descent (`bombieri_stepanov_langSheaf_master_assembly`). We do **not** claim purity ($|\omega| = \sqrt{p}$) or exact degree equality — neither is needed for the sharp Weil upper bounds.
- **Exact `Track6` compatibility boundary:** As noted in Track 21, `PrimeWeierstrassFixedGen p n` is a lightweight record whose axioms alone do not force `ptX`/`ptY` to come from scalar multiplication by a fixed generator. Track 24 constructs the canonical generator record `shortWeierstrassFixedGen` (for any prime-order cofactor-1 smooth short Weierstrass curve) and `secp256k1FixedGen` (wired literally to `Secp256k1.G`, with cofactor-1 proved unconditionally from Hasse's bound via `secp256k1_card_eq_n_and_cofactor_one`), and proves `HasLangSheafGenus4Bound secp256k1FixedGen` with signature character-for-character identical to `Track6.HasLangSheafGenus4Bound`.
- **Standalone import hygiene:** `RhoFloor/Frontier/Track24.lean` imports strictly `Mathlib` and `RhoFloor.FixedGenWeilTransferFloor` (prebuilt core library providing `Secp256k1`, `PrimeWeierstrassFixedGen`, and `HasCcCosYWeilBound`; zero imports of unbuilt frontier tracks).

---

## 3. Architecture & Palomar 10,000-Line Split Plan

`RhoFloor/Frontier/Track24.lean` is **34,031 lines** and compiles cleanly in a single standalone file (`taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean RhoFloor/Frontier/Track24.lean`, exit 0, 0 errors, 0 warnings). For main-tree `RhoFloor` integration respecting the Palomar 10,000-line guideline, it splits cleanly along its six self-contained section boundaries into five acyclic modules of $\le 8{,}600$ lines each:

1. **`Track24Engine.lean` (Lines 1–7,962, ~7,962 lines):**
   - Section 1 (L53–1156): Abstract Multi-Pole Bombieri–Stepanov engine (`multiPole_bombieri_point_bound`), Galois-twist cancellation, power-sum root descent (`bombieri_stepanov_langSheaf_master_assembly`), additive Hilbert 90.
   - Section 2 (L1157–4639): Universal Function-Field Product Formula (`product_formula_integral`), Galois-trace integral-closure base change (`poleSpace_baseChange_finrank_eq`), Universal Function-Field Bombieri Point Bound (`functionField_bombieri_point_bound`).
   - Sections 3A–3C (L4640–7962): Abstract Repartition Riemann–Roch Vanishing (`repartition_riemann_roch_vanishing`), Dedekind `CurveValData` instantiation, closed-point Euler product & Newton recurrence (`dedekind_euler_newton_rec`, `dedekind_proj2_euler_newton_rec`, `exists_roots_of_newton_rec`).
2. **`Track24Curves.lean` (Lines 7,963–14,278, ~6,316 lines):**
   - Section 3C-2 (L7,963–11,883): Smooth elliptic curve `g = 1` RR & all-$m$ exact Lang sequence (`lang_exact_sequence_all_smooth_all_m`).
   - Section 3D (L11,884–14,278): Smooth genus-4 2-shift curve `TwoShiftRing`, `IsDedekindDomain`, `g = 4` RR (`twoShift_dedekind_and_rr`), exact infinite places $\infty_\pm$ (`twoShift_exact_infPlaces`).
3. **`Track24Stage1.lean` (Lines 14,279–19,580, ~5,302 lines):**
   - Section 4 (L14,279–19,580): Characteristic-$p$ Tate matrix residue theorem (`tate_matrix_residue_theorem`), exact residue formula on $C_c$, Abel–Jacobi invariance of $(\Pi_1, \Pi_2)$, complete Stage 1 $L$-polynomiality (`twoShift_stage1_roots_all_cases`), closed-point bridge (`twoShift_pointCharSum_eq_triple_sum`).
4. **`Track24Stage2Galois.lean` (Lines 19,581–28,088, ~8,508 lines):**
   - Section 5A (L19,581–20,712): $|C_c(K)| \ge Q^2 - 135 Q$ (`twoShift_card_lower_bound`) & exact double-count identities (`twoShift_double_count_additive`, `twoShift_double_count_pure_lang`).
   - Section 5B (L20,713–26,214): Single-Lang Galois degree $n$ (`elliptic_finrank_lang_eq_card`), uniform primitive element `P_lang`, double-Lang field $F_X$ irreducibility & untwisting (`twoShift_doubleLang_untwisted_irred`, `twoShift_doubleLang_twisted_equiv_and_field`).
   - Section 5C (L26,215–28,088): Laurent substitution, Artin–Schreier irreducibility & untwisting (`twoShift_doubleLang_AS_irred_and_untwist`), uniform pole clearing from $\overline{\mathbb{F}}_p$. *(Note: splitting at L28,088/L28,089 requires removing `private` from `twoShiftBaseChange_f_eq` at L27,637, or moving it across the boundary, because it is referenced at L32,081 and L32,217.)*
5. **`Track24Stage2AndMain.lean` (Lines 28,089–34,031, ~5,943 lines):**
   - Section 5D (L28,089–32,860): Uniform denominator clearing, duplication bad-tuple bound, recursive $T$-adic Frobenius contraction in $K[[T]]$ (`ps_elliptic_lang_lift`, `ps_artinSchreier_lift`), good-tuple injections (`twoShift_doubleLang_FX_card_le`, `twoShift_doubleLang_FY_card_le`), opaque tower wrappers, and complete Stage 2 upper bounds (`twoShift_doubleLang_pure_stage2_upper`, `twoShift_doubleLang_AS_stage2_upper`).
   - Section 6 (L32,861–34,031): Master all-$m$ & $m = 1$ `G4` theorems, prime-order specialization, concrete Bitcoin `secp256k1` global smoothness, cofactor-1, `HasLangSheafGenus4Bound`, and `HasCcCosYWeilBound (7 / 2)` discharges.

Every resulting shard is strictly under 8,600 lines with clean acyclic imports.

---

## 4. Computational Verification Summary (`verify_track24.py`)

Executed via `taskset -c 2 python3 -W error -B sketches/frontier_tracks/track24_unconditional_g4_weil/verify_track24.py` (**exit 0, 0 errors, 0 warnings, `~8.4s`**):

1. **Test 1 (`G4` bounds across 6 concrete smooth elliptic curves over $p \in \{5, 7, 11, 13, 19\}$):**
   Tested all nonzero shifts $c$ and **all** tuples $(\alpha, \beta, \xi, \eta_1, \eta_2)$ exhaustively for $p \le 7$ ($y^2 = x^3 + x + 1$ at $p=5, n=9$; $y^2 = x^3 + 3$ at $p=7, n=13$; $y^2 = x^3 + 5$ at $p=7, n=7$), and tested explicitly disclosed sampled grids on $y^2 = x^3 + 7$ at $p=11, n=12$, $p=13, n=7$, and noncyclic $p=19, n=12 \cong \mathbb{Z}/6 \times \mathbb{Z}/2$ (including 3 shared-root shifts) — zero violations of $14\sqrt{p} / 12\sqrt{p} / 6\sqrt{p} + 2$.
2. **Test 1B (Non-vacuous $\mathbb{F}_{625}$ ($m=4$) `G4` check & exact $\mathbb{Q}[\zeta_9]$ Newton $c_7 = 0$ through $m=7$):**
   On $E : y^2 = x^3 + x + 1 / \mathbb{F}_5$, $c = 1$: (a) at $m = 4$, $|C_1(\mathbb{F}_{625})| = 740 > 350 (14\cdot 25) > 300 (12\cdot 25) > 152 (6\cdot 25 + 2)$; all 242 tested tuples satisfy the sharp bounds while stripping the phase yields $740 > 350$ (negative control rejected); (b) using exact $\mathbb{Q}[\zeta_9]$ cyclotomic arithmetic (zero floats) for $m = 1, \dots, 7$, exact Newton recurrence gives $c_7 = 0$ for **80/80** nontrivial pure-Lang pairs WITH the projective $+2$ correction and $c_7 \neq 0$ for **80/80** pairs WITHOUT it.
3. **Test 2 (Exact Lang sequence & integer fiber-by-fiber double-count over $\mathbb{F}_{5^2}$):**
   Verified exact Lang sequence surjectivity for $m = 1, 2, 3$ on $y^2 = x^3 + x + 1 / \mathbb{F}_5$ ($n = 9$), exact total double-count $\sum N(P_{01}, P_{02}, j) = 14{,}580 = 9^2 \cdot 5 \cdot 36 = n^2 p |C_c(\mathbb{F}_{25})|$, exact 405-twist histogram `{0: 381, 405: 12, 810: 12}`, and exact integer fiber-by-fiber equality $N(P_{01}, P_{02}, j) = n^2 p \cdot \#\{\mathrm{Tr} = (P_{01}, P_{02}, j)\}$ across all 405 twists (zero floating-point tolerance).
4. **Test 3 (Exact monomial RR dimensions & $\mathbb{P}^1$-trace residue identity on $C_c$):**
   Verified reduced $D_\infty$ monomial counts for $0 \le m \le 14$ ($\dim L(3 D_\infty) = 4$, $\dim L(m D_\infty) = 2m - 3$ for $4 \le m \le 14$) and $x$-pullback counts for $3 \le M \le 14$ ($\dim L(M \cdot x^*(\infty)) = 4M - 3$), plus the exact residue identity $\sum_{P \in U} v_P(g) f(P) = -\mathrm{Res}_{\infty_+}(f g'/g) - \mathrm{Res}_{\infty_-}(f g'/g)$ on $p = 7, y^2 = x^3 + 3, c = 1$ for $x - x_0$, $y_1 - y_0$, $y_2 - y_0$.
5. **Test 4 (Exact pole orders $(m_+, m_-)$ at $\infty_\pm$ over $p \in \{5, 7, 11\}$):**
   Verified for all $p \in \{5, 7, 11\}$, all nonzero $(\xi, \eta_1, \eta_2)$, and all $c \neq 0$ that $m_+, m_- \in \{1, 2, 3\}$ and $2g + m_+ + m_- = 8 + m_+ + m_- \le 14$ ($= 12$ when $\eta_1 = \eta_2 = 0$).
6. **Test 5 (Bitcoin `secp256k1` arithmetic checks):**
   Verified $(-1323)^{(p-1)/3} \bmod p = \texttt{0x851695d49a83f8ef919bb86153cbcb16630fb68aed0a766a3ec693d68e6afa40} \neq 1$, oddness and 64-base Miller–Rabin strong probable-primality of both $p$ and $n$ (with composite negative control $n + 2$ rejected; kernel-verified primality is proved in `FixedGenWeilTransferFloor.lean`), and cofactor-1 Hasse margin inequalities.

---

## 5. File Inventory

- Formalization: [`RhoFloor/Frontier/Track24.lean`](../../../RhoFloor/Frontier/Track24.lean) (34,031 lines)
- Lean status & axiom audit: [`RhoFloor/Frontier/TRACK24_LEAN_STATUS.md`](../../../RhoFloor/Frontier/TRACK24_LEAN_STATUS.md)
- Proof draft: [`PROOF_DRAFT.md`](./PROOF_DRAFT.md)
- Verification script: [`verify_track24.py`](./verify_track24.py)
