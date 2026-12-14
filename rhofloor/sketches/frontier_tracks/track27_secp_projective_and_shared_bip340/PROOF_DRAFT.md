# Track 27 Proof Draft — Projective/Jacobian Genus-0 Jacobi Floors, 2-Party Additively Shared BIP-340 ECDLP, & Public-Key BIP-32/MuSig2/FROST Transport

This document gives the complete mathematical proofs formalized with zero `sorry`, zero custom axioms, and zero unproved hypotheses in [`RhoFloor/Frontier/Track27.lean`](../../../RhoFloor/Frontier/Track27.lean).

---

## Section 1 (Front A): `libsecp256k1` Projective `(X : Z)` & Jacobian `(X : Y : Z)` Point Validation via Elementary Genus-0 Jacobi Sums

### 1.1 Exact Unweighted $\pm 1$ Structure on Bitcoin `secp256k1`
Let $p = p_{\mathrm{secp256k1}} = 2^{256} - 2^{32} - 977$. We verify directly:
1. $p \equiv 1 \pmod 3$, so $\mathbb{F}_p^\times$ has a unique subgroup of cubes of index $3$ and a primitive cube root of unity $\beta \in \mathbb{F}_p^\times$ ($\beta^3 = 1, \beta \neq 1$).
2. $7^{(p-1)/3} \not\equiv 1 \pmod p$ (`secp256k1_seven_not_cube`). Since $-1 = (-1)^3$ is always a cube, $-7$ is also a cubic non-residue mod $p$. Hence
   $$x^3 + 7 \neq 0 \quad \forall x \in \mathbb{F}_p.$$
3. Consequently, the quadratic character $\chi_2 : \mathbb{F}_p \to \{0, \pm 1\}$ satisfies
   $$\chi_2(x^3 + 7) \in \{-1, +1\} \quad \forall x \in \mathbb{F}_p,$$
   and $\chi_2(x^3 + 7) = +1$ iff $x^3 + 7$ is a nonzero square (i.e. $x$ is a valid affine $x$-coordinate on $E : y^2 = x^3 + 7$). In `Track27.lean` (`boolSign_isSquareBool_eq_neg_quadChar`), the Boolean sign convention maps `true ↦ -1, false ↦ +1`, so `boolSign (isSquareBool (x^3 + 7)) = -χ₂(x^3 + 7)` (negating a matrix preserves operator norm, sign-rank, `UPP`, `THR_W`, `MAJ`, and `THR_s ∘ THR` identically). Therefore BOTH the projective validity matrix $M_{\mathrm{proj}}(X, Z) = -\chi_2((X/Z)^3 + 7)$ and the Jacobian validity matrix $M_{\mathrm{jac}}(X, Z) = -\chi_2((X/Z^2)^3 + 7)$ on $(\mathbb{F}_p^\times)^2$ are **exact unweighted $\pm 1$ sign matrices** (zero minorant loss, zero $2/\pi$ loss, zero $B_E$ error term!).

### 1.2 Multiplicative DFT: Exact $2/3$ Vanishing & 3-Jacobi-Sum Collapse
Let $p \ge 5$ be prime with $p \equiv 1 \pmod 3$, let $b \in \mathbb{F}_p^\times$, and let $\chi \in \widehat{\mathbb{F}_p^\times}$ be any multiplicative character ($\chi(0) = 0$). Define the multiplicative DFT of $f(u) = \chi_2(u^3 + b)$:
$$\widehat{f}(\chi) := \sum_{u \in \mathbb{F}_p^\times} \chi(u)\, \chi_2(u^3 + b).$$

**Lemma A.1 (Exact $2/3$ Vanishing — `mulChar_cubic_quadChar_sum_eq_zero_of_apply_ne_one`).**
Let $\beta \in \mathbb{F}_p^\times$ satisfy $\beta^3 = 1$ with $\beta \neq 1$ (a primitive cube root of unity). Changing variables $u \mapsto \beta u$ on $\mathbb{F}_p^\times$ leaves $u^3 + b$ invariant and multiplies the sum by $\chi(\beta)$:
$$\widehat{f}(\chi) = \chi(\beta)\,\widehat{f}(\chi) \implies (\chi(\beta) - 1)\,\widehat{f}(\chi) = 0.$$
Thus whenever $\chi(\beta) \neq 1$, **$\widehat{f}(\chi) = 0$ identically** (and by cyclicity of $\mathbb{F}_p^\times$, the triggering characters with $\chi(\beta) \neq 1$ constitute exactly $\frac{2}{3}(p - 1)$ of the $p - 1$ characters).

**Lemma A.2 (3-Jacobi-Sum Collapse & Uniform $\le 3\sqrt{p}$ Bound — `norm_mulChar_cubic_quadChar_sum_le`).**
Suppose $\chi(\beta) = 1$ (for a primitive cube root of unity $\beta \neq 1$, $\beta^3 = 1$). Since $\mathbb{F}_p^\times$ is cyclic of order $p - 1$ divisible by $3$, $\chi = \alpha^3$ for some multiplicative character $\alpha$, and there exists a cubic character $\rho$ of exact order $3$ such that
$$\#\{u \in \mathbb{F}_p^\times : u^3 = w\} = 1 + \rho(w) + \rho^2(w) \quad \forall w \in \mathbb{F}_p^\times.$$
Grouping by $w = u^3 \in \mathbb{F}_p^\times$ and substituting $w = -b \cdot a$ (a bijection on $\mathbb{F}_p^\times$ since $b \neq 0$):
- **Case $\chi \neq 1$:** Each character $\alpha \rho^j$ ($j \in \{0, 1, 2\}$) is nontrivial (if $\alpha \rho^j = 1$ then $\chi = \alpha^3 = \rho^{-3j} = 1$, contradiction) and vanishes at $0$, so extending $a$ from $\mathbb{F}_p^\times$ to $\mathbb{F}_p$ adds $0$:
  $$\widehat{f}(\chi) = \chi_2(b) \sum_{j=0}^{2} (\alpha \rho^j)(-b)\, J(\alpha \rho^j, \chi_2), \qquad J(\psi, \chi_2) := \sum_{a \in \mathbb{F}_p} \psi(a)\,\chi_2(1 - a).$$
  By elementary Gauss-sum arithmetic (`norm_jacobiSum_quadCharC_le`), $|J(\psi, \chi_2)| \le \sqrt{p}$ for EVERY multiplicative character $\psi$:
  - if $\psi = 1$, $J(1, \chi_2) = \sum_{a \neq 0} \chi_2(1 - a) = -\chi_2(1) = -1$ (so $|J| = 1 \le \sqrt{p}$);
  - if $\psi = \chi_2$, $J(\chi_2, \chi_2) = -\chi_2(-1)$ (so $|J| = 1 \le \sqrt{p}$);
  - if $\psi \notin \{1, \chi_2\}$, then $\psi \chi_2 \neq 1$, so $J(\psi, \chi_2) = \tau(\psi)\tau(\chi_2) / \tau(\psi\chi_2)$ has exact modulus $\sqrt{p}\cdot\sqrt{p}/\sqrt{p} = \sqrt{p}$.
  By triangle inequality, $|\widehat{f}(\chi)| \le 3\sqrt{p}$.
- **Case $\chi = 1$:** Here $\alpha = 1$, and grouping $u \in \mathbb{F}_p^\times$ gives
  $$\widehat{f}(1) = \sum_{w \in \mathbb{F}_p^\times} (1 + \rho(w) + \rho^2(w))\chi_2(w + b) = -\chi_2(b) + \chi_2(b)\bigl(\rho(-b) J(\rho, \chi_2) + \rho^2(-b) J(\rho^2, \chi_2)\bigr),$$
  since $\sum_{w \in \mathbb{F}_p} \chi_2(w + b) = 0$ and $\rho(0) = \rho^2(0) = 0$. Since $|J(\rho, \chi_2)| = |J(\rho^2, \chi_2)| = \sqrt{p}$ and $1 \le \sqrt{p}$,
  $$|\widehat{f}(1)| \le 2\sqrt{p} + 1 \le 3\sqrt{p}.$$
Thus $|\widehat{f}(\chi)| \le 3\sqrt{p}$ for **ALL $p - 1$ characters $\chi$** — using ZERO Stepanov, ZERO Weil, ZERO $G_4$!

### 1.3 Projective & Jacobian Operator Norms (`mulDiv_and_mulDivSq_hasOpNormLe`)
For ANY function $f : \mathbb{F}_p^\times \to \mathbb{R}$ with $\max_\chi |\widehat{f}(\chi)| \le B$:
1. **Projective matrix $M_{\mathrm{proj}}(X, Z) = f(X / Z)$:** By Parseval on the finite abelian group $\mathbb{F}_p^\times$, $M_{\mathrm{proj}}$ is diagonalized by the orthonormal character basis $\{v_\chi\}$ with eigenvalues $\widehat{f}(\chi^{-1})$, hence
   $$\|M_{\mathrm{proj}}\|_{\mathrm{op}} \le B.$$
2. **Jacobian matrix $M_{\mathrm{jac}}(X, Z) = f(X / Z^2)$:** For any column vector $v : \mathbb{F}_p^\times \to \mathbb{R}$, define the folded vector $v^{\mathrm{sq}}(w) := \sum_{Z^2 = w} v(Z)$. Because $Z \mapsto Z^2$ is $2$-to-$1$ onto the subgroup of squares in $\mathbb{F}_p^\times$, Cauchy–Schwarz on each $2$-element fiber $\{Z, -Z\}$ gives
   $$|v^{\mathrm{sq}}(w)|^2 \le 2 \sum_{Z^2 = w} |v(Z)|^2 \implies \|v^{\mathrm{sq}}\|_2^2 \le 2\|v\|_2^2.$$
   Since $(M_{\mathrm{jac}} v)(X) = \sum_{w \in \mathbb{F}_p^\times} f(X/w)\, v^{\mathrm{sq}}(w) = (M_{\mathrm{proj}} v^{\mathrm{sq}})(X)$, we immediately get
   $$\|M_{\mathrm{jac}} v\|_2 = \|M_{\mathrm{proj}} v^{\mathrm{sq}}\|_2 \le B \|v^{\mathrm{sq}}\|_2 \le \sqrt{2}\, B \|v\|_2.$$
Applying this with $B = 3\sqrt{p}$ gives **$\|M_{\mathrm{proj}}\|_{\mathrm{op}} \le 3\sqrt{p}$** and **$\|M_{\mathrm{jac}}\|_{\mathrm{op}} \le 3\sqrt{2}\sqrt{p}$**.

### 1.4 Unweighted Forster / `UPP` / `THR_W` / Muroga Transfer (`secp256k1_projective_valid_floors`, `secp256k1_jacobian_valid_floors`)
Because $M_{\mathrm{proj}}$ and $M_{\mathrm{jac}}$ are exact $\pm 1$ matrices on $(\mathbb{F}_p^\times)^2$ (and injective submatrices on `Cube 255 × Cube 255` via $u \mapsto u + 1 \in \mathbb{F}_p^\times$ since $2^{255} < p - 1$):
- Forster's theorem gives $\operatorname{signRank}(M) \ge N / \|M\|_{\mathrm{op}}$:
  - Projective on $(\mathbb{F}_p^\times)^2$: $(p - 1)/(3\sqrt{p}) > 2^{126}$ $\implies$ `signRank > 2^126`, `UPP ≥ 127`.
  - Projective on `Cube 255`: $2^{255}/(3\sqrt{p}) > 2^{125}$ $\implies$ `signRank > 2^125`, `UPP ≥ 126`.
  - Jacobian on $(\mathbb{F}_p^\times)^2$: $(p - 1)/(3\sqrt{2}\sqrt{p}) > 2^{125}$ $\implies$ `signRank > 2^125`, `UPP ≥ 126`.
  - Jacobian on `Cube 255`: $2^{255}/(3\sqrt{2}\sqrt{p}) > 2^{124}$ $\implies$ `signRank > 2^124`, `UPP ≥ 125`.
- Nuclear-norm staircase + Muroga bound (`stairConst (2^255) + 1 ≤ 116`):
  - For both Projective and Jacobian: $2^{255} / (116 \cdot 3\sqrt{2}\sqrt{p}) > 2^{118} > M(56)$ $\implies$ `THR_W ∘ RealLTF > 2^118`, `MAJ_s ∘ RealLTF / evalLTF > 2^118` (510-bit), and **`THR_s ∘ THR ≥ 57`**!

---

## Section 2 (Front B): 2-Party Additively Shared BIP-340 Public-Key ECDLP (`x(k • G) = u + v mod p`) via Track 21 `E1` + Track 22 `sineMask`

### 2.1 Smooth Odd Scalar Masks (`sineMask` and `msbSinMask`)
Let $n \ge 3$ be an odd prime.
1. **For `lsb(k)`:** Use Track 22's anti-aliased odd sine mask $t_{\mathrm{lsb}}(k) := s_n(k) = (-1)^{k \bmod 2} \sin(\pi k / n)$ (`sc = 1`, `freq = (n - 1)/2`, `c_+ = i/2`, `c_- = -i/2`, `|c_+| + |c_-| = 1`):
   - $t_{\mathrm{lsb}}(-k) = -t_{\mathrm{lsb}}(k)$,
   - $t_{\mathrm{lsb}}(k) \cdot (-1)^{\mathrm{lsb}(k)} = |\sin(\pi k / n)| \ge 0$ for all $k \in (\mathbb{Z}/n\mathbb{Z})^\times$.
   *(Replacing the sharp step function `oddParitySign` whose Fourier $L^1$ norm is $\approx 114$ with `sineMask` whose $L^1$ norm is $1$ yields a **+5 bit gain** on `lsb(k)`!)*
2. **For the upper-half predicate `msb(k) := decide (n < 2 * k.val)`** (i.e., $2k > n$, distinct from the highest binary bit of a fixed-width scalar encoding): Define `msbSinMask n k := Real.sin (2 * π * k.val / n)` (`sc = 2`, `freq = 1`, `c_+ = -i/2`, `c_- = i/2`, `|c_+| + |c_-| = 1`):
   - $t_{\mathrm{msb}}(-k) = -t_{\mathrm{msb}}(k)$,
   - On $0 < k < n/2$, $\sin(2\pi k / n) > 0$ and $\mathrm{msb}(k) = \mathrm{false}$ ($+1$); on $n/2 < k < n$, $\sin(2\pi k / n) < 0$ and $\mathrm{msb}(k) = \mathrm{true}$ ($-1$).
   - Hence $t_{\mathrm{msb}}(k) \cdot (-1)^{\mathrm{msb}(k)} = |\sin(2\pi k / n)| \ge 0$ for all $k \in (\mathbb{Z}/n\mathbb{Z})^\times$.

### 2.2 Constructive Two-Point Fiber Pairing & Exact Zero Weight on Non-Curve Pairs
Let $E : y^2 = x^3 + ax + b$ over $\mathbb{F}_p$ ($p \ge 5$ prime) be a cofactor-1 prime-order curve generated by $G$ of prime order $n \ge 3$. Inside `shared_bip340_ecdlp_master_floors`, define the **unscaled** 1D fiber-sum witness `W` and minorant `m` on $\mathbb{F}_p$:
$$W(x) := \sum_{\substack{k \in (\mathbb{Z}/n\mathbb{Z})^\times \\ x(k \cdot G) = x}} s_p(y(k \cdot G))\, t(k), \qquad m(x) := \sum_{\substack{k \in (\mathbb{Z}/n\mathbb{Z})^\times \\ x(k \cdot G) = x}} L_{M_0}\!\left(\frac{\pi y(k \cdot G)}{p}\right)\, L_{M_0}\!\left(\frac{sc \cdot \pi k}{n}\right),$$
where $L_{M_0}(\theta) = \mu_{M_0} - \sum_{m=1}^{M_0} \frac{4}{\pi(4m^2 - 1)}\cos(2m\theta)$ is Track 22's exact trigonometric minorant ($0 \le L_{M_0}(\theta) \le |\sin\theta|$, $\mu_{M_0} = \frac{2}{\pi}(1 - \frac{1}{2M_0 + 1})$).

**Key Fiber Identity (inside `shared_bip340_ecdlp_master_floors`):**
- If $x \notin x(E(\mathbb{F}_p) \setminus \{O\})$ (invalid / non-curve $x$): the sum is empty, so **$W(x) = 0$ and $m(x) = 0$ identically**! Thus any total Boolean completion $F(u, v)$ is **100% unconstrained on non-curve pairs** $u + v$.
- If $x = x(k_e \cdot G)$ with canonical even $y_e = y(k_e \cdot G)$ ($y_e \neq 0$ since $n$ is odd prime, so $E$ has no $2$-torsion): the fiber $\{k \in (\mathbb{Z}/n\mathbb{Z})^\times : x(k \cdot G) = x\}$ has **exact size $2$**, namely $\{k_e, -k_e\}$ with $y((-k_e)\cdot G) = -y_e \bmod p$. Since BOTH $s_p$ and $t$ are **odd**,
  $$s_p(-y_e)\, t(-k_e) = (-s_p(y_e))(-t(k_e)) = s_p(y_e)\, t(k_e)!$$
  Therefore the two fiber terms add constructively to the **doubled** valid-fiber value:
  $$W(x) = 2\, s_p(y_e)\, t(k_e) = 2\sin(\pi y_e / p)\, t(k_e),$$
  which has the EXACT sign $(-1)^{\mathrm{tgt}(k_e)}$ and satisfies $0 \le m(x) \le |W(x)| = W(x)\cdot (-1)^{\mathrm{tgt}(k_e)}$!

### 2.3 Direct Wiring to Track 21's Unconditional `E1` (ZERO `G4`!)
1. **Witness Fourier Spectrum (`hM_op` inside `shared_bip340_ecdlp_master_floors`):** Expanding $s_p(y) = \frac{i}{2}\psi_p(h_p y) - \frac{i}{2}\psi_p(-h_p y)$ and $t(k) = c_+ \psi_n(\mathrm{freq}\cdot k) + c_- \psi_n(-\mathrm{freq}\cdot k)$ (with $|c_+| + |c_-| = 1$), the additive Fourier transform of $W$ on $\mathbb{Z}/p\mathbb{Z}$ decomposes into $4$ pure `E1` sums whose absolute coefficient weights sum to $(\frac{1}{2} + \frac{1}{2})(|c_+| + |c_-|) = 1$, each with $\eta = \pm h_p \neq 0$ and hence bounded by $4\sqrt{p}$ via Track 21's `E1`:
   $$|\widehat{W}(\xi)| = \left|\sum_{k \in (\mathbb{Z}/n\mathbb{Z})^\times} s_p(y(k\cdot G))\, t(k)\, \psi_p(\xi x(k\cdot G))\right| \le 1 \cdot 4\sqrt{p} = 4\sqrt{p} \qquad \forall \xi \in \mathbb{Z}/p\mathbb{Z}.$$
2. **Minorant Error Spectrum (`hE_op` inside `shared_bip340_ecdlp_master_floors`):** Let $\mu_{\mathrm{tot}} := \mu_{M_0}^2 (n - 1)/p$ and $e(x) := m(x) - \mu_{\mathrm{tot}}$. Expanding $L_{M_0}(\pi y/p) L_{M_0}(sc\cdot\pi k / n)$ into $(0,0)$ + pure-$y$ ($\eta \neq 0$, $4\sqrt{p}$) + pure-$k$ ($\alpha \neq 0, \eta = 0$) + cross-terms ($\eta \neq 0$, $4\sqrt{p}$):
   - Total cosine coefficient sum is $\sum_{m=1}^{M_0} \frac{4}{\pi(4m^2 - 1)} = \mu_{M_0}$ (telescoping!), so each of the four groups carries total $\ell^1$ weight $\mu_{M_0}^2$.
   - At $\xi = 0$: the $(0,0)$ term equals $\mu_{M_0}^2 (n - 1)$ and cancels $\sum_{x \in \mathbb{Z}/p\mathbb{Z}} \mu_{\mathrm{tot}} = \mu_{M_0}^2 (n - 1)$ **identically**! Meanwhile, because $k = 0$ is excluded from $(\mathbb{Z}/n\mathbb{Z})^\times$, each nontrivial pure-scalar character sum satisfies $\sum_{k \in (\mathbb{Z}/n\mathbb{Z})^\times} \psi_n(\alpha k) = -1$ (modulus $1 \le 3\sqrt{p}$, via `hPureLang` / `Track21.cofactor_one_zero_additive_nontriv_eq_neg_one`), while pure-$y$ and cross terms are bounded by $4\sqrt{p}$ each, leaving
     $$|\widehat{e}(0)| \le (4 + 3 + 4)\,\mu_{M_0}^2\sqrt{p} = 11\,\mu_{M_0}^2\sqrt{p} \le 14\,\mu_{M_0}^2\sqrt{p}.$$
   - At $\xi \neq 0$: $\sum_x \mu_{\mathrm{tot}}\psi_p(\xi x) = 0$; the $(0,0)$ term contributes $\le 3\mu_{M_0}^2\sqrt{p}$ ($\alpha = 0, \eta = 0, \xi \neq 0$ `E1` bound $\le 3\sqrt{p}$), pure-$y$ contributes $\le 4\mu_{M_0}^2\sqrt{p}$, pure-$k$ contributes $\le 3\mu_{M_0}^2\sqrt{p}$, and cross contributes $\le 4\mu_{M_0}^2\sqrt{p}$, summing to
     $$|\widehat{e}(\xi)| \le (3 + 4 + 3 + 4)\,\mu_{M_0}^2\sqrt{p} = 14\,\mu_{M_0}^2\sqrt{p}.$$
3. **Hankel Operator Norms & Forster / Nuclear-Norm Transfer (`shared_bip340_ecdlp_master_floors`):**
   Setting $M_W(u, v) = W(u + v)$ and $E(u, v) = m(u + v) - \mu_{\mathrm{tot}}$ on $\mathbb{Z}/p\mathbb{Z}$ (and restricting injectively to `Cube w`), Parseval gives $\|M_W\|_{\mathrm{op}} \le B_M = 4\sqrt{p}$ and $\|E\|_{\mathrm{op}} \le B_E = 14\mu^2\sqrt{p}$. For EVERY total Boolean completion $F$:
   - $\operatorname{signRank}(M_F) \ge \frac{\mu_{\mathrm{tot}} N}{B_M + B_E}$,
   - $\mathrm{weightSum}(C) \ge \frac{\mu_{\mathrm{tot}} \cdot 2^w - B_E}{(\mathrm{stairConst}(2^w) + 1) B_M}$.
4. **Literal Instantiations ($M_0 = 100$, $\mu \in (0.6334, 0.6335)$):**
   - **Bitcoin `secp256k1` (`secp256k1_shared_bip340_lsb_floors`, `secp256k1_shared_bip340_msb_floors`):**
     - `signRank > 2^123` (`log₂ > 123.41`, `≈ 123.417`), `UPP ≥ 124` (`ZMod p`);
     - `signRank > 2^122` (`log₂ > 122.41`, `≈ 122.417`), `UPP ≥ 123`, `THR_W ∘ RealLTF > 3 · 2^115`, `MAJ_s ∘ RealLTF / evalLTF > 3 · 2^115`, **`THR_s ∘ THR ≥ 57`** (`Cube 255`).
   - **Literal `NIST P-521` (`p521_full_E1_sharp_weil_unconditional`, `p521_shared_bip340_lsb_floors`, `p521_shared_bip340_msb_floors`):**
     - Wiring `Track21.nist_type_a_neg3_full_E1_sharp_weil` + `P521UnconditionalECPP.p521_n_prime` discharges `E1` unconditionally!
     - `signRank > 2^255` (`log₂ > 255.91`, `≈ 255.917`), `UPP ≥ 256` (`ZMod p521_p`);
     - `signRank > 2^254` (`log₂ > 254.91`, `≈ 254.917`), `UPP ≥ 255`, `THR_W ∘ RealLTF > 2^248`, `MAJ_s ∘ RealLTF / evalLTF > 2^248`, **`THR_s ∘ THR ≥ 102`** (`Cube 520`).

---

## Section 3 (Front C): Universal Bijection-Invariance Transport & Public-Key BIP-32 / MuSig2 / FROST / Adaptor Corollaries

1. **Universal Transport (`bijection_transport_opNorm`, `bijection_transport_floors`):**
   Given bijections $e_X : X' \simeq X$ and $e_Y : Y' \simeq Y$, the pullback $F'(x', y') := F(e_X(x'), e_Y(y'))$ induces exact comap constructions on `UPPProtocol`, `ThrOfLTF`, `MajOfLTF`, and `RealThrOfLTF` preserving `depth`, `weightSum`, and gate count `s` identically, while `signRank_submatrix_equiv` and `hasOpNormLe_submatrix_equiv` preserve `signRank` and `HasOpNormLe` identically.
2. **Unconditional `E1` Discharge on `secp256k1` and `NIST P-521`:**
   - `secp256k1_hasLangSheafE1_unconditional` discharges `Track22.HasSecp256k1LangSheafE1` directly from Track 21's `secp256k1_full_E1_sharp_weil`.
   - `p521_taproot_unconditional_floors` directly wires `p521_full_E1_sharp_weil_unconditional` into Track 22's `taproot_keyTweak_master_floors` (giving `2^257`, `258`, `2^248` / **`102` gates** for `y_parity` and `9 · 2^246` / **`103` gates** for `LSB(x)` on literal `p521_G`).
3. **Cofactor-1 Public-Key Re-Indexing (`cofactor_one_bip32_xpub_transport`, `cofactor_one_musig2_transport`):**
   Since $e : \mathbb{Z}/n\mathbb{Z} \xrightarrow{\sim} E(\mathbb{F}_p)$ ($k \mapsto k \cdot G$) is a group isomorphism (note that $E(\mathbb{F}_p)$ includes the identity point $O = 0 \cdot G$, with coordinate projections `affPointX`/`affPointY` totalized to $0$ at $O$):
   - **BIP-32 `xpub`:** $P_0 + t \cdot G = (e^{-1}(P_0) + t) \cdot G$, using bijections $(e^{-1}, \mathrm{id})$.
   - **MuSig2 / FROST / Adaptor ($c_1, c_2 \neq 0$, arbitrary $Q_0$):**
     $$c_1 \cdot P_1 + c_2 \cdot P_2 + Q_0 = \bigl(\underbrace{c_1 e^{-1}(P_1) + e^{-1}(Q_0)}_{e_1(P_1)} + \underbrace{c_2 e^{-1}(P_2)}_{e_2(P_2)}\bigr) \cdot G,$$
     where $e_1, e_2 : E(\mathbb{F}_p) \xrightarrow{\sim} \mathbb{Z}/n\mathbb{Z}$ are bijections because $c_1, c_2 \in (\mathbb{Z}/n\mathbb{Z})^\times$! Specializing $c_1 = c_2 = 1, Q_0 = O$ yields the Schnorr adaptor / Lightning PTLC nonce tweak $R' = R + T$ (`secp256k1_schnorr_adaptor_floors`). On `NIST P-521`, `p521_bip32_xpub_and_musig2_unconditional_floors` exports full-domain + `P521PubKey520 × Cube 520` (`2^256`, `THR_W`, `102`/`103` gates) for BIP-32 `xpub`, and full-domain `2^257 < signRank` & `258 ≤ UPP` on `E × E` for MuSig2/FROST/adaptor.
