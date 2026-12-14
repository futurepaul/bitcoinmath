# Complete Mathematical Exposition & Theorem Concordance (`modmul-mc-secp-p521`)

All theorems below are **100% formalized and pure-kernel verified** in [`ModMulMC/`](./ModMulMC/) and exported through [`Solution.lean`](./Solution.lean) (zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide` / `Lean.ofReduceBool`, zero `unsafe`/`implemented_by`/`extern`, zero `maxHeartbeats` overrides, zero warnings under `--wfail`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`; [`Challenge.lean`](./Challenge.lean) provides the corresponding 18 headline theorem signatures with intentional `sorry` stubs verified against `Solution.lean` by [`Audit.lean`](./Audit.lean), with zero `sorry` in definitions).

> **Transparent Option & Resource Note:** `set_option maxRecDepth 65536` is enabled in the certificate and proof modules so pure-kernel big-`Nat` reduction succeeds without `native_decide`, and `ModMulMC/P521Cert.lean` sets `Elab.async false` to hold peak RSS strictly **`< 1 GiB`** (`~711 MiB` under `MemoryMax=8G`, `LEAN_NUM_THREADS=1`). Zero `maxHeartbeats` overrides appear anywhere.
> **Scope Reminder:** Both cryptographic lower bounds apply to **two-input unsigned little-endian binary modular multiplication** $(x, y) \mapsto (x \cdot y) \bmod p$ (even when correctness is promised only on canonical valid pairs $0 \le x, y < p$), NOT to unary maps such as $x \mapsto x^3 + 7 \bmod p$ or ECDLP / modular inversion.

Independent finite-control and certificate cross-checks are provided in [`verify_track28.py`](./verify_track28.py).

---

## Section 1. Unrestricted Circuit Models, Promise-Domain Degree Filtration (`MC ≥ D + r - 2`), & Exact Sharpness

### 1.1 Unrestricted `MCCircuit` and Full 16-Gate `B₂` Transfer (`b2_to_mc_simulation`)

- **Affine forms (`MCAffine k`):** A pair `(const : Bool, mask : Fin k → Bool)` evaluating $v : \operatorname{Fin} k \to \mathrm{Bool}$ to
  $$\operatorname{const} \oplus \bigoplus_{i : \operatorname{Fin} k} (\operatorname{mask}(i) \wedge v(i)).$$
- **Unrestricted `MCCircuit n m`:** A straight-line `MCProgram n mcSize` of `mcSize` `AND` gates of arbitrary depth and fan-out, where 0-indexed gate $t$ multiplies two arbitrary $\mathbb{F}_2$-affine forms over the $n$ primary inputs and previous $t$ gate outputs, followed by $m$ output affine forms (`outputs : Fin m → MCAffine (n + mcSize)`).
- **Promise-domain vs. total correctness:** Given a promise $P : (\operatorname{Fin} n \to \mathrm{Bool}) \to \mathrm{Prop}$ and target map $F : (\operatorname{Fin} n \to \mathrm{Bool}) \to \operatorname{Fin} m \to \mathrm{Bool}$, `C.computesOn P F` requires $\forall x,\, P(x) \to C.\mathrm{eval}(x) = F(x)$. Total correctness `C.computes F` is the special case $P \equiv \mathrm{True}$.
- **Full 16-gate `B₂` circuit (`B2Circuit n m`) & exact classification:** Every gate applies an arbitrary binary operation `op : Bool → Bool → Bool` (`B2Op`). The 16 operations of `B₂` partition into:
  - **8 affine operations:** 2 constants (`false`, `true`), 4 unary projections/negations ($a, \neg a, b, \neg b$), and 2 binary linear operations (`XOR`, `XNOR`);
  - **8 nonlinear AND-type operations:** those depending essentially on both arguments and not binary linear, captured exactly by
    $$\mathrm{isAndTypeB2Op}(\mathrm{op}) := \mathrm{isEssentialB2Op}(\mathrm{op}) \mathbin{\&\&} !\mathrm{isLinearB2Op}(\mathrm{op}).$$
    *(Notice `!isLinearB2Op` alone also includes constants and unary gates, so `isEssentialB2Op` is strictly needed.)*
  - `B2Circuit.nonlinearGateCount` counts gates satisfying `isAndTypeB2Op`. Every non-AND-type gate evaluates as an explicit affine form of its inputs, while every AND-type gate writes as $c_0 \oplus ((f_L \oplus a) \wedge (f_R \oplus b))$. Structural induction over `B2Program` compiles every `B2Circuit` into a pointwise-equivalent `MCCircuit` (`ModMulMC.Proofs.b2Circuit_to_mcCircuit`) with `mcSize = B.nonlinearGateCount` (`b2_to_mc_simulation`), preserving `computesOn P F` for every promise $P$.

### 1.2 ANF Degree Filtration (`PolyLe N d`) & Prefix-Gate Degree Bound (`mcProgram_wire_mem_polyLe`, `mcProgram_gate_mem_polyLe`)

Following Claus-Peter Schnorr (1989) and Joan Boyar & Magnus Gausdal Find (2018, *Theoretical Computer Science* 720:36–46, §3.1 Theorem 5):

- Define the multilinear monomial $\mathrm{monom}(S)(x) := \prod_{i \in S} \mathrm{boolToZ2}(x_i) \in \mathbb{F}_2$ for $S \subseteq \operatorname{Fin} N$, and define `PolyLe N d` as the $\mathbb{F}_2$-span of $\{\mathrm{monom}(S) \mid |S| \le d\}$.
- **Product closure:** Since $b^2 = b$ in $\mathbb{F}_2$, $\mathrm{monom}(S_1) \cdot \mathrm{monom}(S_2) = \mathrm{monom}(S_1 \cup S_2)$ with $|S_1 \cup S_2| \le |S_1| + |S_2|$, giving $\mathrm{PolyLe}(N, d_1) \cdot \mathrm{PolyLe}(N, d_2) \subseteq \mathrm{PolyLe}(N, d_1 + d_2)$.
- **Quadratic substitution:** Substituting a quadratic $q \in \mathrm{PolyLe}(N, 2)$ into the last coordinate of any $f \in \mathrm{PolyLe}(N + 1, d)$ lands in $\mathrm{PolyLe}(N, d + 1)$ (on $\mathrm{monom}(S)$ with $|S| \le d$: if $\mathrm{last} \notin S$ degree stays $\le d$; if $\mathrm{last} \in S$, $|S \setminus \{\mathrm{last}\}| \le d - 1$ and multiplying by $q$ lands in degree $\le (d - 1) + 2 = d + 1$).
- **Induction on gate count (`mcProgram_wire_mem_polyLe`, `mcProgram_gate_mem_polyLe`):** For $g = 0$, every wire is an input coordinate ($\in \mathrm{PolyLe}(N, 1)$). For $g + 1$, peel the earliest AND gate (`peelFirstGate`), whose output $q(x) = L_0(x) R_0(x)$ lies in $\mathrm{PolyLe}(N, 2)$, leaving a $g$-gate program on $N + 1$ inputs; applying the induction hypothesis and quadratic substitution proves every wire of a $g$-gate program lies in $\mathrm{PolyLe}(N, g + 1)$, and restricting to the $(t + 1)$-gate prefix proves 0-indexed gate $t$ lies in $\mathrm{PolyLe}(N, t + 2)$. $\square$

### 1.3 Coordinate-Face Annihilation & Promise-Domain Lower Bound (`MC ≥ D + r - 2`)

- A coordinate face `F : CoordFace N` fixes all coordinates outside `F.free` to `F.base`, with dimension `F.dim := F.free.card`, point set `facePoints F`, parity sum `faceSum F f := ∑ x ∈ facePoints F, f x` in $\mathbb{F}_2$, and vector output parity row `faceRow F func j := faceSum F (fun x => boolToZ2 (func x j))`.
- **Involution annihilation (`faceSum_eq_zero_of_mem_polyLe`):** If $f \in \mathrm{PolyLe}(N, d)$ with $d < F.\mathrm{dim}$, then for every generator $\mathrm{monom}(S)$ with $|S| \le d < |F.\mathrm{free}|$, pick $j \in F.\mathrm{free} \setminus S$. Flipping coordinate $j$ (`Function.update x j true`) bijects $\{x \in \mathrm{facePoints}(F) \mid x_j = 0\}$ onto $\{x \in \mathrm{facePoints}(F) \mid x_j = 1\}$ while leaving $\mathrm{monom}(S)$ invariant, so the $\mathbb{F}_2$-sum vanishes.
- **Master promise-domain lower bound (`mc_ge_of_face_rowSpan_finrank`, `mc_ge_add_sub_two_of_face_rank`, `mc_ge_of_face_full_span`, `b2_nl_ge_of_face_full_span`):** Suppose every face $F_a$ ($a \in \operatorname{Fin} K$) lies inside the promise domain $P$ and satisfies $F_a.\mathrm{dim} \ge D \ge 2$. For any `MCCircuit` $C$ with `C.computesOn P func`, every constant, primary input ($\deg \le 1$), and gate $t < D - 2$ ($\deg \le t + 2 \le D - 1 < F_a.\mathrm{dim}$) is annihilated by `faceSum (faces a)`. Hence each row `faceRow (faces a) func` is an $\mathbb{F}_2$-linear combination of the $s := C.\mathrm{mcSize} - (D - 2)$ output-mask rows for gates $t \ge D - 2$, giving
  $$\operatorname{finrank}_{\mathbb{F}_2} \operatorname{span}\{\mathrm{faceRow}(F_a, \mathrm{func})\} \;\le\; C.\mathrm{mcSize} - (D - 2).$$
  Whenever $1 \le r \le \operatorname{finrank}$, truncated subtraction cannot underflow, yielding **$D + r - 2 \le C.\mathrm{mcSize}$** (and **$D + m - 2 \le B.\mathrm{nonlinearGateCount}$** in the full-span `B₂` case via `b2_to_mc_simulation`). $\square$

### 1.4 Exact Sharpness (`sharpness_degree_filtration_exact`)

For every $D \ge 2$ and $r \ge 1$, define `sharpTarget D r` on $(D - 1) + r$ inputs by $F(x, y)_j := \bigl(\bigwedge_{i=0}^{D-2} x_i\bigr) \wedge y_j$.
- **Upper bound:** Compute the prefix product $\bigwedge_{i=0}^{D-2} x_i$ using $D - 2$ AND gates (`andChainProg`), then multiply by each $y_j$ using $r$ AND gates (`appendMulY`), for exact `mcSize = D + r - 2`.
- **Matching lower bound:** The $r$ faces $F_a$ ($a \in \operatorname{Fin} r$) with all $x_i$ and $y_a$ free (other $y_j = 0$) each have dimension $D$ and face-parity row $e_a$, giving full rank $r$ and `D + r - 2 ≤ C.mcSize`. $\square$

---

## Section 2. Unified Arithmetic Collapse: Strips, Reciprocity, & Zero-Parity `D`-Vector Recurrence

Fix an odd modulus $p > 0$, width $w \ge 2$ ($L = 2^w < p$), and $y > 0$. Evaluating the $n$-bit parity vector
$$W(p, y, L) := \bigoplus_{x=0}^{L-1} \bigl((x \cdot y) \bmod p\bigr)$$
directly bit-by-bit via Euclidean floor sums would require $8{,}536{,}064$ `(y, bit)` evaluations for NIST `P-521` and $69{,}369{,}344$ `(strip, bit)` evaluations for Bitcoin `secp256k1` (`67,239,680` at $w = 255$ plus `2,129,664` at $w = 254$). To verify all witnesses 100% inside the pure Lean 4.36.0 kernel without `native_decide`, we prove sound a five-stage exact collapse in `ModMulMC/EngineAndSharpness.lean`:

1. **Strip partition (`ModMulMC.Proofs.strip_partition_sum`):** Partition $x \in [0, L)$ by quotient $j = \lfloor x y / p \rfloor \in [0, J)$, where $J = \lfloor y(L - 1) / p \rfloor + 1$ and $k = J - 1$. Strip $j$ runs over $x \in [\mathrm{lo}_j, \mathrm{hi}_j)$ with $\mathrm{lo}_j = \lceil j p / y \rceil$, residue $v_j + y \cdot i$, and starting offset $v_j = y \cdot \mathrm{lo}_j - j p = (j \cdot (-p \bmod y)) \bmod y \in [0, y)$.
2. **Threshold-crossing reciprocity (`ModMulMC.Proofs.threshold_reciprocity`):** For any arithmetic progression $(L_j, y, v_j)$ ($0 \le v_j < y$) and **any** upper bound $M$ satisfying $v_j + y(L_j - 1) \le M < v_j + y L_j$, setting $Z = \lfloor M / 2^b \rfloor$:
   $$\sum_{i=0}^{L_j - 1} \left\lfloor \frac{v_j + y \cdot i}{2^b} \right\rfloor \;\equiv\; L_j \cdot Z + \sum_{t=1}^{Z} \left\lfloor \frac{t \cdot 2^b + y - 1 - v_j}{y} \right\rfloor \pmod 2.$$
   Critically, $M = p - 1$ satisfies the inequality simultaneously for **every** complete strip $0 \le j < k$ and **every** bit $b$.
3. **Quotient + indicator split & odd-`y` elimination:** Writing $t \cdot 2^b = q \cdot y + r$ ($0 \le r < y$),
   $$\left\lfloor \frac{t \cdot 2^b + y - 1 - v}{y} \right\rfloor = \left\lfloor \frac{t \cdot 2^b}{y} \right\rfloor + \mathbf{1}\bigl[v < (t \cdot 2^b) \bmod y\bigr].$$
   When $y$ is odd and $b \ge 1$, $t \cdot 2^b$ is even so $\lfloor t \cdot 2^b / y \rfloor \equiv (t \cdot 2^b) \bmod y \pmod 2$. Combining both terms merges the quotient and indicator parities into a single bitmask $P_{\mathrm{total}} = P_{\mathrm{strict}} \oplus (\text{odd } \#\text{strips} \;?\; \mathrm{oddMask} : 0)$.
4. **Zero-parity top-down `D`-vector recurrence (`ModMulMC.Proofs.evalOddD_sound`):** Define the reversed bitmask $D_{\mathrm{init}}(k) := P_{\mathrm{total}}((u - k) \bmod u)$ (so $D_{\mathrm{init}}(0) = 0$) and
   $$D(Z, i) := \bigoplus_{t=0}^{\lfloor Z / 2^i \rfloor} \operatorname{rotMod}_u\!\bigl(D_{\mathrm{init}},\; (t \cdot 2^i) \bmod u\bigr).$$
   Splitting $t \in [0, 2 z_{\mathrm{prev}} + d]$ into even $t = 2s$ and odd $t = 2s + 1$ gives the exact $O(1)$ top-down recurrence:
   - $d = 1$: $D(Z, i) = D(Z, i + 1) \oplus \operatorname{rotMod}_u(D(Z, i + 1),\, 2^i \bmod u)$;
   - $d = 0, z_{\mathrm{prev}} = 0$: $D(Z, i) = D_{\mathrm{init}}$;
   - $d = 0, z_{\mathrm{prev}} > 0$: $D(Z, i) = D(Z, i + 1) \oplus \operatorname{rotMod}_u(D(Z, i + 1),\, 2^i \bmod u) \oplus \operatorname{rotMod}_u(D_{\mathrm{init}},\, ((2 z_{\mathrm{prev}} + 1) \cdot 2^i) \bmod u)$.

   Bit `0` of $D(Z, i)$ directly equals $\bigoplus_{t=1}^{\lfloor Z / 2^i \rfloor} P_{\mathrm{total}}((t \cdot 2^i) \bmod u)$, completely eliminating all popcount and parity loops.
5. **Euclidean floor sum (`ModMulMC.Proofs.fsRaw_sound`):** For $b = 0$ and any odd $p$, $((x y) \bmod p) \bmod 2 \equiv x y + \lfloor x y / p \rfloor \pmod 2$; since $\sum_{x < 2^w} x$ is even for $w \ge 2$, bit `0` equals $\mathrm{floorSum}(2^w, p, y, 0) \bmod 2$.

---

## Section 3. Flagship Target 1 — Literal NIST `P-521` Modular Multiplication (`MC ≥ 1,052`, `B₂ ≥ 1,052`)

Here $n = 521$, $p = 2^{521} - 1$ (`p521Mod`), and `ValidP521Pair` requires $0 \le x, y < 2^{521} - 1$.

1. **Mersenne cyclic bit-rotation (`ModMulMC.Proofs.rotL521_eq_mul_two_pow_mod`, `bitZ2_mul_two_pow_mod_p521`):** Left-rotating an $n$-bit string $v_x$ ($\mathrm{bitsToNat}(v_x) < p$) by $s$ multiplies $x$ by $2^s \bmod p$, preserves $< p$, and left-rotates `p521MulBits (v_x, v_y)` by $s$.
2. **Single-`D`-loop quarter-row collapse & complete 4-term bit-0 derivation (`ModMulMC.Proofs.p521OddU_sound`):**
   For any odd $u = 4k + r < 2^{14}$ ($r \in \{1, 3\}$), the final strip satisfies
   $$\mathrm{lastVal} = r \cdot 2^{519} - (3k + r) \;\le\; r \cdot 2^{519} - 1 \;<\; r \cdot 2^{519} + k = \mathrm{lastVal} + u,$$
   so $M_{\mathrm{last}} = r \cdot 2^{519} - 1$ works uniformly across **all 521 bits**. For $1 \le i \le 518$, both $\lfloor (p - 1) / 2^i \rfloor = 2^{521 - i} - 1$ and $\lfloor M_{\mathrm{last}} / 2^i \rfloor = r \cdot 2^{519 - i} - 1$ have all-ones tails, merging $D_{\mathrm{comp}}$ and $D_{\mathrm{last}}$ into **one single `D` vector** (`D_{519} = Dc_{519} ⊕ Dl_{519}`) stepped by one branch-free loop `D ← D ⊕ rotMod(D, hm)` (unrolled 8x via `loopD8_eq_loopD1`).

   **Complete 4-term bit-0 derivation (`ModMulMC/P521Cert.lean`, proved in `ModMulMC/P521Bounds.lean`):**
   Taking one final step $D_0 := D_1 \oplus \operatorname{rotMod}_u(D_1, 1)$ sums $P_c((u - t \bmod u) \bmod u)$ over $t \in [0, 2^{521})$ and $P_l((u - t \bmod u) \bmod u)$ over $t \in [0, r \cdot 2^{519})$. Comparing with threshold-crossing reciprocity at $b = 0$:
   - Complete strips have $M_c = 2^{521} - 2$ (even), so $\mathrm{loLast} \cdot M_c \equiv 0 \pmod 2$;
   - The last strip has $M_l = r \cdot 2^{519} - 1$ (odd), contributing **`loOdd = loLast & 1`**;
   - At $b = 0$, $t \cdot 2^0 = t$ is no longer unconditionally even, so $\lfloor t / u \rfloor \equiv (t \bmod u) + t \pmod 2$ adds an extra term $t$ per strip: for each complete strip, $\sum_{t=1}^{2^{521} - 2} t = (2^{520} - 1)(2^{521} - 1) \equiv 1 \pmod 2$, contributing **`k & 1`** across the $k$ complete strips, while for the last strip $\sum_{t=1}^{r \cdot 2^{519} - 1} t \equiv 0 \pmod 2$;
   - The $D_0$ sum covers $t \in [0, 2^{521})$ whereas the complete-strip reciprocity sum stops at $M_c = 2^{521} - 2 = p - 1$, so removing the single missing endpoint $t = 2^{521} - 1 = p$ subtracts **`exBit = bitZ2 Pc ((u - p % u) % u)`** (note $t = 0$ contributes $P_c(0) = 0$).

   Combining all four terms yields the exact zero-`fs` bit-0 identity:
   $$\operatorname{bit}_0 \;=\; (D_0 \mathbin{\&} 1) \;\oplus\; \operatorname{exBit} \;\oplus\; \operatorname{loOdd} \;\oplus\; (k \mathbin{\&} 1).$$
3. **Kernel quarter-face & 243-rotation certificates (`ModMulMC.Proofs.p521_quarter_faceRow_eq`):** Expanding all `8,192` odd $u < 2^{14}$ via $y = 2^e u$ rotation produces the exact 521-bit row $r_0$ (`P521Cert.p521QuarterVal`, Hamming weight `274`) on the 533-dim face $x < 2^{519}, y < 2^{14}$. Rotating $x$ gives 521 valid 533-dim faces with rows $\operatorname{rotL521}(r_0, s)$. `P521Cert.p521_rot_mask_cert` certifies that the 243-rotation mask `p521RotMask` combines rotations of $r_0$ to $3 = e_0 + e_1$, generating all $e_0 + e_j$ ($j \in \operatorname{Fin} 521$) by cyclic rotation and telescoping.
4. **Order-argument coprimality & 534-dim half-face all-ones row (`ModMulMC.Proofs.p521_coprime_of_lt_32768`, `mersenne_half_all_bits_eq`, `p521_half_faceRow_eq_ones`):**
   - Any prime divisor $q \mid 2^{521} - 1$ is odd and satisfies $\operatorname{orderOf}(2 \in \mathbb{F}_q^\times) = 521$ (since $521$ is prime), hence $1042 \mid q - 1$ by Fermat's Little Theorem. Checking all **31** candidates $q = 1042 m + 1 < 32{,}768$ (`P521Cert.p521_no_small_factor_cert`) certifies $\gcd(y, 2^{521} - 1) = 1$ for every $1 \le y < 32{,}768$.
   - On $[1, 2^{520})$, the `±`-pairing bijection $x \mapsto 2x$ ($x < 2^{519}$) and $x \mapsto p - 2x$ ($x \ge 2^{519}$) proves all 521 bit parities of $\bigoplus_{x < 2^{520}} ((x y) \bmod p)$ coincide for every $y$ coprime to $p$.
   - Pure-kernel `fsRaw` (`P521Cert.p521_half_bit0_cert`) certifies bit `0` equals `1` on the 534-dim valid face $x < 2^{520}, 2^{14} \le y < 2^{15}$, giving the all-ones row $\mathbf{1} = \sum_{j=0}^{520} e_j$.
5. **Full rank `521` & Bound `1,052` (`p521_faces_full_span`, `p521_modMul_mc_ge_1052_on_valid`, `p521_modMul_b2_nl_ge_1052_on_valid`):** Because $521$ is odd, $\bigl(\sum_{j=0}^{520} (e_0 + e_j)\bigr) + \mathbf{1} = e_0$, spanning all of $\mathbb{F}_2^{521}$. Applying `mc_ge_of_face_full_span` and `b2_nl_ge_of_face_full_span` at $D = 533, m = 521$ yields
   $$\mathrm{MC}(\text{P-521 modMul}) \ge 533 + 521 - 2 = 1{,}052, \qquad \mathrm{NL}_{B_2}(\text{P-521 modMul}) \ge 1{,}052$$
   on canonical valid pairs $0 \le x, y < 2^{521} - 1$ (and hence on the total domain). $\square$

---

## Section 4. Flagship Target 2 — Literal Bitcoin `secp256k1` Modular Multiplication (`MC ≥ 515`, `B₂ ≥ 515`)

Here $n = 256$, $p = 2^{256} - 2^{32} - 977$ (`secp256k1P`), and `ValidSecp256k1Pair` requires $0 \le x, y < p$.

1. **Zero-parity `D`-vector + closed-form low-bit strip soundness (`ModMulMC.Proofs.secpStripFast_sound`):**
   Rather than evaluating `69,369,344` `(strip, bit)` pairs (`67,239,680` across $w = 255$ plus `2,129,664` across $w = 254$) directly, factor $y = 2^e u$ ($u$ odd):
   - **High bits $b > e$:** Dividing numerator and denominator by $2^e$ maps strip offsets $v_j$ to $\lfloor v_j / 2^e \rfloor$ (with $\lfloor v_j / 2^e \rfloor < m \iff v_j < m \cdot 2^e$, so $P_u$ is sampled directly from $P_y$ at multiples of $2^e$) and evaluates `wCompHi ⊕ wLastHi` via `evalOddD`.
   - **Low bits $1 \le b \le e$:** Because $2^b \mid y$, setting $m_b = y / 2^b$ collapses the floor sum over $t \in [1, Z_b]$ to the exact $O(1)$ closed-form block-mask parity `lowBitFromA`.
   - **Bit `0`:** Evaluated via `fsRaw`.
2. **Pure-kernel binary-tree & left-inverse certificates (`ModMulMC/SecpCert.lean`, `ModMulMC.Proofs.secp256k1_faces_full_span`):**
   - `secp255Tree_eq` and `secp254Tree_eq` certify all `1,024` strip XORs at $w = 255$ and all `256` strip XORs at $w = 254$ via kernel `rfl`.
   - `secp_face_params_ok` verifies all `256` faces $(w_i, m_i)$ ($252$ with $w_i = 255$, $4$ with $w_i = 254$) satisfy $w_i + \operatorname{popcount}(m_i) \ge 261$ and lie strictly inside `ValidSecp256k1Pair`.
   - `secp_rows_match_0..3` certify all `256` submask-XOR face rows, and `secp_left_inv_0..3` certify the `256 × 256` $\mathbb{F}_2$ left inverse $L M = I_{256}$.
3. **Full rank `256` & Bound `515` (`secp256k1_modMul_mc_ge_515_on_valid`, `secp256k1_modMul_b2_nl_ge_515_on_valid`):** Applying `mc_ge_of_face_full_span` and `b2_nl_ge_of_face_full_span` at $D = 261, m = 256$ yields
   $$\mathrm{MC}(\text{secp256k1 modMul}) \ge 261 + 256 - 2 = 515, \qquad \mathrm{NL}_{B_2}(\text{secp256k1 modMul}) \ge 515$$
   on canonical valid pairs $0 \le x, y < 2^{256} - 2^{32} - 977$ (and hence on the total domain). $\square$

---

## Section 5. Unified Master Capstone & Theorem Concordance

`ModMulMC.track28_modmul_mc_master` packages all four canonical valid-pair cryptographic lower bounds (`P-521` `MCCircuit ≥ 1,052`, `P-521` `B₂ NL ≥ 1,052`, `secp256k1` `MCCircuit ≥ 515`, `secp256k1` `B₂ NL ≥ 515`) together with `sharpness_degree_filtration_exact` into a single theorem.

### Attribution & Lineage Summary

- **Track 3 (`cave-math/geometry/product`, commit `1baba66` & durable `rank_witnesses.json` at commit `7656288`):** Credited as the originator of the high-degree modular-multiplication face constructions, Mersenne cyclic bit-rotation, strip-partition / threshold-crossing reciprocity, `±`-pairing coprimality shortcut, and compact rank witnesses (`243`-rotation `1 + X` for NIST `P-521`; `256 × 256` left inverse for Bitcoin `secp256k1`).
- **Joan Boyar & Magnus Gausdal Find (2018):** *Multiplicative Complexity of Vector Valued Boolean Functions*, *Theoretical Computer Science* 720:36–46, §3.1 Theorem 5 (repeated-degree quotient-rank precedent $D + r - 2$).
- **Claus-Peter Schnorr (1989):** *The Multiplicative Complexity of Boolean Functions*, *AAECC-6*, LNCS 357, pp. 45–58 (arbitrary-depth `MCCircuit` model and ANF prefix-gate degree bound).

### Complete Headline Theorem Concordance (`Solution.lean` ↔ `Challenge.lean`)

| # | Public Declaration (`Solution.lean` / `Challenge.lean`) | Mathematical Statement |
|---|---|---|
| 1 | `ModMulMC.b2_to_mc_simulation` | Exact pointwise simulation of any `B2Circuit` by `MCCircuit` with `mcSize = nonlinearGateCount` |
| 2 | `ModMulMC.mcProgram_wire_mem_polyLe` | Every wire of a $g$-AND `MCProgram` lies in `PolyLe n (g + 1)` |
| 3 | `ModMulMC.mcProgram_gate_mem_polyLe` | 0-indexed gate $t$ of any `MCProgram` lies in `PolyLe n (t + 2)` |
| 4 | `ModMulMC.faceSum_eq_zero_of_mem_polyLe` | Coordinate face of dim $> d$ annihilates `PolyLe N d` |
| 5 | `ModMulMC.mc_ge_of_face_rowSpan_finrank` | Promise-domain face-row rank $\le C.\mathrm{mcSize} - (D - 2)$ |
| 6 | `ModMulMC.mc_ge_add_sub_two_of_face_rank` | Promise-domain lower bound $D + r - 2 \le C.\mathrm{mcSize}$ ($r \ge 1$) |
| 7 | `ModMulMC.mc_ge_of_face_full_span` | Full-span specialization $D + m - 2 \le C.\mathrm{mcSize}$ |
| 8 | `ModMulMC.b2_nl_ge_of_face_full_span` | Full 16-gate `B₂` transfer $D + m - 2 \le B.\mathrm{nonlinearGateCount}$ |
| 9 | `ModMulMC.sharpness_degree_filtration_exact` | Exact sharpness $\mathrm{MC}(\mathrm{sharpTarget}\; D\; r) = D + r - 2$ for all $D \ge 2, r \ge 1$ |
| 10 | `ModMulMC.p521_modMul_mc_ge_1052_on_valid` | NIST `P-521` modular multiplication (`MCCircuit`, valid pairs): `1052 ≤ C.mcSize` |
| 11 | `ModMulMC.p521_modMul_mc_ge_1052` | NIST `P-521` modular multiplication (`MCCircuit`, total domain): `1052 ≤ C.mcSize` |
| 12 | `ModMulMC.p521_modMul_b2_nl_ge_1052_on_valid` | NIST `P-521` modular multiplication (full `B₂`, valid pairs): `1052 ≤ B.nonlinearGateCount` |
| 13 | `ModMulMC.p521_modMul_b2_nl_ge_1052` | NIST `P-521` modular multiplication (full `B₂`, total domain): `1052 ≤ B.nonlinearGateCount` |
| 14 | `ModMulMC.secp256k1_modMul_mc_ge_515_on_valid` | Bitcoin `secp256k1` modular multiplication (`MCCircuit`, valid pairs): `515 ≤ C.mcSize` |
| 15 | `ModMulMC.secp256k1_modMul_mc_ge_515` | Bitcoin `secp256k1` modular multiplication (`MCCircuit`, total domain): `515 ≤ C.mcSize` |
| 16 | `ModMulMC.secp256k1_modMul_b2_nl_ge_515_on_valid` | Bitcoin `secp256k1` modular multiplication (full `B₂`, valid pairs): `515 ≤ B.nonlinearGateCount` |
| 17 | `ModMulMC.secp256k1_modMul_b2_nl_ge_515` | Bitcoin `secp256k1` modular multiplication (full `B₂`, total domain): `515 ≤ B.nonlinearGateCount` |
| 18 | `ModMulMC.track28_modmul_mc_master` | Unified master capstone bundling all 4 valid-pair bounds and exact sharpness |
