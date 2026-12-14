# Track 28 Proof Draft — Unrestricted Modular Multiplication AND Lower Bounds (`NIST P-521 ≥ 1,052` & Bitcoin `secp256k1 ≥ 515`)

## 1. Unrestricted Boolean Circuit Model & Exact Degree-Filtration Theorem (`MC ≥ D + r - 2`)

### 1.1 Circuit Models (`MCCircuit` and `B2Circuit`)
- An `MCAffine k` is a pair `(const : Bool, mask : Fin k → Bool)` evaluating `v : Fin k → Bool` to
  $$\text{const} \oplus \bigoplus_{i : \text{Fin } k} (\text{mask}(i) \wedge v(i)).$$
- An `MCProgram n g` is a straight-line sequence of `g` AND gates (`MCGate (n + k)`) of arbitrary depth and arbitrary fan-out, where gate `t` (`0 ≤ t < g`) multiplies two arbitrary `𝔽₂`-affine combinations of the `n` primary inputs and previous `t` gate outputs.
- An `MCCircuit n m` consists of `mcSize : ℕ`, `prog : MCProgram n mcSize`, and `outputs : Fin m → MCAffine (n + mcSize)`.
- Given a promise domain `P : (Fin n → Bool) → Prop` and target map `F : (Fin n → Bool) → Fin m → Bool`, `C.computesOn P F` asserts `∀ x, P x → C.eval x = F x`. Total correctness `C.computes F` is the special case `P = fun _ => True`.
- A full 16-gate `B2Circuit n m` allows any binary Boolean gate `op : Bool → Bool → Bool` (`B2Op`). As formalized in `Track28.lean:185–195` and `256–260`, the 16 operations of `B₂` partition into **8 affine operations** (2 constants, 4 unary projections/negations, and 2 binary XOR/XNOR operations) and **8 nonlinear AND-type operations** (those depending essentially on both arguments and not affine, captured by `isAndTypeB2Op op := isEssentialB2Op op && !isLinearB2Op op`; note that `!isLinearB2Op` alone also includes constants and unary ops, so `isEssentialB2Op` is essential). `B2Circuit.nonlinearGateCount` counts gates satisfying `isAndTypeB2Op`. Every `B2Circuit` simulates pointwise to an `MCCircuit` with `mcSize = C.nonlinearGateCount` (`b2Circuit_to_mcCircuit_mcSize`, `b2Circuit_to_mcCircuit_eval`), preserving `computesOn P F` for EVERY promise `P`.

### 1.2 ANF Degree Filtration (`PolyLe N d`) & Prefix-Gate Degree Bound (`deg(gate_t) ≤ t + 2`)
- Define `monom S : (Fin N → Bool) → ZMod 2` by `fun x => ∏ i ∈ S, boolToZ2 (x i)` for `S : Finset (Fin N)`.
- Define `PolyLe N d : Submodule (ZMod 2) ((Fin N → Bool) → ZMod 2)` as `Submodule.span (ZMod 2) {monom S | S.card ≤ d}`.
- **Product closure (`polyLe_mul`):** Because `b * b = b` in `ZMod 2`, `monom S₁ * monom S₂ = monom (S₁ ∪ S₂)` with `|S₁ ∪ S₂| ≤ |S₁| + |S₂|`; extending bilinearly yields `PolyLe N d₁ · PolyLe N d₂ ⊆ PolyLe N (d₁ + d₂)`.
- **Quadratic substitution (`polyLe_subst_quad`):** If `f ∈ PolyLe (N + 1) d` and `q ∈ PolyLe N 2`, then substituting `t := q(x)` into the last coordinate of `f` lands in `PolyLe N (d + 1)`. Indeed, on any generator `monom S` (`|S| ≤ d`), if `last ∉ S` the degree stays `|S| ≤ d ≤ d + 1`; if `last ∈ S`, then `monom S (x, q(x)) = monom (S \ {last}) x * q(x)` which lies in `PolyLe N ((d - 1) + 2) = PolyLe N (d + 1)`.
- **Program wire degree bound (`mcProgram_wire_mem_polyLe`):** By induction on `g : ℕ` (universally quantified over `N`), every wire of `P : MCProgram N g` lies in `PolyLe N (g + 1)`. For `g = 0`, wires are coordinates (`∈ PolyLe N 1`). For `g + 1`, peel the first gate `gate₀` (`q(x) = L₀(x) R₀(x) ∈ PolyLe N 2`) to obtain a `g`-gate program on `N + 1` inputs `(x, t)`; by IH every wire lies in `PolyLe (N + 1) (g + 1)`, and substituting `t := q(x)` lands in `PolyLe N (g + 2)`.
- **Prefix-gate degree bound (`mcProgram_gate_mem_polyLe`):** Restricting to the `(t + 1)`-gate prefix shows gate `t` (`0 ≤ t < g`) lies in `PolyLe N (t + 2)` (Boyar–Find / Schnorr bound).

### 1.3 Coordinate Face Annihilation & Promise-Domain Floor (`MC ≥ D + r - 2`)
- A coordinate face `F : CoordFace N` consists of `base : Fin N → Bool` and `free : Finset (Fin N)` (dimension `F.dim := F.free.card`). Its point set is `facePoints F := {x | ∀ i ∉ F.free, x i = F.base i}`, and its parity functional is `faceSum F f := ∑ x ∈ facePoints F, f x` in `ZMod 2`.
- **Annihilation (`faceSum_eq_zero_of_mem_polyLe`):** If `f ∈ PolyLe N d` with `d < F.dim`, then `faceSum F f = 0`. For each monomial `monom S` with `|S| ≤ d < |F.free|`, pick `j ∈ F.free \ S`. Splitting `facePoints F` into `{x | x j = false}` and `{x | x j = true}` paired by `Function.update x j true`, `monom S` is invariant under flipping `j`, so the sum equals `S₀ + S₀ = 0` in `ZMod 2`.
- **Master Graded Quotient Rank Theorem (`mc_ge_of_face_rowSpan_finrank`):** Let `F : Fin K → CoordFace N` be faces with `∀ a, D ≤ (F a).dim` (`D ≥ 2`) and `∀ a, ∀ x ∈ facePoints (F a), P x`. Let `M a j := faceSum (F a) (fun x => boolToZ2 (func x j))`. For any `C : MCCircuit N m` computing `func` on `P`, every primary input, constant, and gate `t < D - 2` lies in `PolyLe N (D - 1)` and is annihilated by every `faceSum (F a)`. Thus each row `M a` is a `ZMod 2`-linear combination of the `s = C.mcSize - (D - 2)` output-mask rows of gates `t ≥ D - 2`. Hence `rowRank(M) ≤ C.mcSize - (D - 2)`. Whenever `1 ≤ rowRank(M)`, truncated subtraction cannot underflow, giving **`D + rowRank(M) - 2 ≤ C.mcSize`** (and identically `D + rowRank(M) - 2 ≤ B.nonlinearGateCount` for `B2Circuit`).
- **Exact Sharpness (`sharpness_degree_filtration_exact`):** For all `D ≥ 2, r ≥ 1`, `F(x, y)_j = (∏_{i=0}^{D-2} x_i) ∧ y_j` on `(D - 1) + r` inputs has an explicit `(D + r - 2)`-AND circuit AND `r` faces of dimension `D` whose face-parity matrix is `I_r`, giving exact `MC = D + r - 2`.

---

## 2. Unified Arithmetic Collapse: Strips, Reciprocity, & Zero-Parity `D`-Vector Recurrence

Fix an odd modulus `p > 0`, width `w ≥ 2` (`L = 2^w < p`), and `y > 0`. We evaluate the exact `n`-bit XOR
$$W(p, y, L) := \bigoplus_{x=0}^{L-1} \bigl((x \cdot y) \bmod p\bigr).$$

1. **Strip partition (`strip_partition_sum`):** Partition `x ∈ [0, L)` by `j = ⌊x * y / p⌋` (`0 ≤ j < J`, `J = ⌊(y * (L - 1)) / p⌋ + 1`). Strip `j` is `[lo_j, hi_j)` with `lo_j = ⌈j * p / y⌉`, `hi_j = min(L, lo_{j+1})`, and residue `v_j + y * i` (`0 ≤ v_j = y * lo_j - j * p < y`).
2. **Threshold-crossing reciprocity (`threshold_reciprocity`):** For any strip `(L_j, y, v_j)` (`0 ≤ v_j < y`) and ANY integer `M` satisfying `v_j + y * (L_j - 1) ≤ M < v_j + y * L_j`, setting `Z = ⌊M / 2^b⌋`:
   $$\sum_{i=0}^{L_j - 1} \left\lfloor \frac{v_j + y \cdot i}{2^b} \right\rfloor \equiv L_j \cdot Z + \sum_{t=1}^{Z} \left\lfloor \frac{t \cdot 2^b + y - 1 - v_j}{y} \right\rfloor \pmod 2.$$
   Crucially, `M = p - 1` works uniformly for **all** complete strips `0 ≤ j < J - 1` and **all** bits `b` (no special case for low bits!).
3. **Quotient + Indicator Split & Odd-`y` Elimination:** Writing `t * 2^b = q * y + r` (`0 ≤ r < y`),
   $$\left\lfloor \frac{t \cdot 2^b + y - 1 - v}{y} \right\rfloor = \left\lfloor \frac{t \cdot 2^b}{y} \right\rfloor + \mathbf{1}[v < (t \cdot 2^b) \bmod y].$$
   When `y` is odd and `b ≥ 1`, `t * 2^b` is even, so `⌊t * 2^b / y⌋ ≡ (t * 2^b) mod y [MOD 2]`. Thus both terms combine into a single bit-vector inner product against `P_total = P_strict ⊕ (n_strips_odd ? oddMask : 0)`.
4. **Zero-Parity Top-Down `D`-Vector Recurrence (`evalOddD_sound`):** Defining the reciprocal vector `D_init(k) = P_total((u - k) % u)` (so `D_init(0) = 0`) and
   $$D(Z, i) := \bigoplus_{t=0}^{Z \ggg i} \text{rotMod}_u(D_{\text{init}}, (t \cdot 2^i) \bmod u),$$
   splitting `t ∈ [0, 2 * z_prev + d]` into even `t = 2s` and odd `t = 2s + 1` gives the `O(1)` transition:
   - `d = 1`: `D(Z, i) = D(Z, i + 1) ⊕ rotMod_u(D(Z, i + 1), 2^i % u)`.
   - `d = 0, z_prev = 0`: `D(Z, i) = D_init`.
   - `d = 0, z_prev > 0`: `D(Z, i) = D(Z, i + 1) ⊕ rotMod_u(D(Z, i + 1), 2^i % u) ⊕ rotMod_u(D_init, ((2 * z_prev + 1) * 2^i) % u)`.
   Bit `0` of `D(Z, i)` directly equals `∑_{t=1}^{Z >>> i} P_total((t * 2^i) % u) mod 2` — **eliminating all popcount/parity calls**!
5. **Euclidean Floor Sum (`fsRaw_sound`):** For `b = 0` and any odd `p`, `((x * y) % p) % 2 ≡ x * y + ⌊x * y / p⌋ [MOD 2]`; since `∑_{x < 2^w} x` is even for `w ≥ 2`, bit `0` equals `fs(2^w, p, y) mod 2`.

---

## 3. Flagship Target 1: Literal NIST `P-521` (`MC ≥ 1,052`)

- Set `n = 521`, `p = 2^521 - 1` (`ValidP521Pair`: `0 ≤ x, y < p`).
- **Mersenne cyclic bit-rotation (`rotL521_eq_mul_two_pow_mod`, `bitZ2_mul_two_pow_mod_p521`):** Left-rotating an `n`-bit string `v_x` (`bitsToNat v_x < p`) by `s` multiplies `x` by `2^s mod p`, preserves `< p`, and left-rotates `modMulBits 521 p (v_x, v_y)` by `s`.
- **Single-`D`-loop quarter-row collapse (`p521OddU_sound`):** For odd `u = 4k + r < 2^14` (`r ∈ {1, 3}`), the last strip satisfies `lastVal = r * 2^519 - (3k + r) ≤ r * 2^519 - 1 < r * 2^519 + k = lastVal + u`, so `M_last = r * 2^519 - 1` works uniformly for **all** `521` bits! Hence for `1 ≤ i ≤ 518`, `Z_comp >>> i = 2^{521-i} - 1` and `Z_last >>> i = r * 2^{519-i} - 1` are **all-ones tails**, allowing `D_comp` and `D_last` to merge into **one single `D` vector** (`D_{519} = Dc_{519} ⊕ Dl_{519}`) updated by one branch-free loop `D ← D ⊕ rotMod(D, hm)`! At bit `0` (`P521Cert.lean:154–158`, proved in `Track28.lean:4247–4364`), one final step `D₀ = D₁ ⊕ rotMod(D₁, 1)` sums `Pc((u - t % u) % u)` over `t ∈ [0, 2^521)` and `Pl((u - t % u) % u)` over `t ∈ [0, r * 2^519)`. In the reciprocity formula at `b = 0`, `M_c = 2^521 - 2` is even (`loLast * M_c ≡ 0`), `M_l = r * 2^519 - 1` is odd (contributing `loOdd = loLast & 1`), `p521_hq0` adds `t` per strip (`∑_{t=1}^{2^521 - 2} t ≡ 1` contributes `k & 1`, while `∑_{t=1}^{r * 2^519 - 1} t ≡ 0`), and dropping the missing endpoint `t = 2^521 - 1 = p` from `[0, 2^521)` contributes `exBit = bitZ2 Pc ((u - p % u) % u)`. Combining all four terms gives the exact bit-0 formula $\text{bit}_0 = (D_0 \mathbin{\&} 1) \oplus \text{exBit} \oplus \text{loOdd} \oplus (k \mathbin{\&} 1)$ (e.g., evaluating to `1` at `u = 9`, matching both literal enumeration and Lean).
- **Kernel certificate (`P521Cert.p521_quarter_row_cert`):** Expands all `8,192` odd `u < 2^14` via `y = 2^e * u` rotation into the exact 521-bit face-parity row `r₀` (`p521QuarterVal`, Hamming weight `274`) on the 533-dim face `F₀` (`x < 2^519, y < 2^14`). Rotating `x` yields 521 valid 533-dim faces `F₀, ..., F₅₂₀` with rows `rotL521 r₀ s`.
- **243-rotation span certificate (`P521Cert.p521_rot_mask_cert`):** `combineRot521 r₀ p521RotMask = 3 = e₀ + e₁`. Cyclic rotation yields `e_j + e_{(j+1) % 521}` for all `j`, hence by telescoping `e₀ + e_j` for all `j : Fin 521`.
- **Coprimality via 31 candidates (`p521_coprime_of_lt_32768`):** Any prime factor `q ∣ 2^521 - 1` is odd and satisfies `orderOf (2 : (ZMod q)ˣ) = 521` (since `521` is prime), hence `1042 ∣ q - 1`. Checking the 31 candidates `q = 1042 * k + 1 < 32768` (`P521Cert.p521_no_small_factor_cert`) proves every `1 ≤ y < 32768` is coprime to `p`.
- **Half-face all-ones row (`p521_half_faceRow_eq_ones`):** On the 534-dim valid face `x < 2^520, 2^14 ≤ y < 2^15`, `±`-pairing modulo `p` shows all 521 output bits have identical parity for every `y` coprime to `p`; `P521Cert.p521_half_bit0_cert` certifies bit `0` equals `1`, giving the all-ones row `1 = ∑_j e_j`.
- **Full rank `521` & Bound `1,052`:** Since `521` is odd, `(∑_{j : Fin 521} (e₀ + e_j)) + 1 = e₀`, so all `e_j` lie in the row span (`rank = 521`). At minimum face dimension `D = 533`, **`MC(modMul P521) ≥ 533 + 521 - 2 = 1,052`** (`p521_modMul_mc_ge_1052_on_valid`, `p521_modMul_b2_nl_ge_1052_on_valid`).

---

## 4. Flagship Target 2: Literal Bitcoin `secp256k1` (`MC ≥ 515`)

- Set `n = 256`, `p = 2^256 - 2^32 - 977` (`ValidSecp256k1Pair`: `0 ≤ x, y < p`).
- Write `y = 2^e * u` (`u` odd). For all high bits `b > e`, dividing numerator and denominator by `2^e` maps strip residues `v_j` to `v_j >>> e` (`v_j >>> e < m ↔ v_j < m * 2^e`, so `P_u` is sampled directly from `P_y` at multiples of `2^e`) and evaluates `wCompHi ⊕ wLastHi` via `evalOddD`. For `1 ≤ b ≤ e`, `2^b ∣ y` reduces the floor sum over `t = 1 .. Z` to the exact `O(1)` closed-form `lowBitFromA`. Bit `0` uses `fsRaw`.
- **Kernel certificate (`SecpCert`):** Certifies all `1,024` strip XORs at `w = 255` (`secp255Tree_eq`) and all `256` strip XORs at `w = 254` (`secp254Tree_eq`), verifies all `256` faces `(w_i, m_i)` satisfy `w_i ∈ {254, 255}` and `w_i + popcount(m_i) ≥ 261` (`secp_face_params_ok`), verifies all `256` submask-XOR face rows (`secp_rows_match_0..3`), and certifies the `256 × 256` `𝔽₂` left inverse `L * M = I_256` (`secp_left_inv_0..3`).
- **Full rank `256` & Bound `515`:** At minimum face dimension `D = 261`, **`MC(modMul secp256k1) ≥ 261 + 256 - 2 = 515`** (`secp256k1_modMul_mc_ge_515_on_valid`, `secp256k1_modMul_b2_nl_ge_515_on_valid`).

---

## 5. Attribution & Mathematical Lineage

- **Track 3 (`cave-math/geometry/product`, commit `1baba66`):** Computational proof and discovery of the high-degree modular-multiplication faces for NIST `P-521` (`≥ 1,052`) and Bitcoin `secp256k1` (`≥ 515`), Mersenne cyclic bit-rotation, strip-partition / threshold-crossing reciprocity, and the `±`-pairing coprimality shortcut.
- **Durable Rank-Witness Archive:** `cave-math/geometry/product/rank_witnesses.json` (commit `7656288`; working snapshot `modmul_1baba66_ranks.json`), providing the 243-rotation `1 + X` witness for `P-521` and the `256 × 256` left-inverse witness for `secp256k1`, both independently certified inside the Lean 4.36 kernel.
- **Boyar & Find (2018) & Schnorr Degree Bound:** Boyar & Find, *"Multiplicative Complexity of Vector Valued Boolean Functions"*, TCS 720:36–46, §3.1 Theorem 5 (repeated-degree `D + r - 2` quotient-rank precedent) and Schnorr's ANF prefix-gate degree bound (`deg(gate_t) ≤ t + 2`).
