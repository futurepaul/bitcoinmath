# Track 16 (`Track 11B` / `Track 6C`) Brief: Twisted Elliptic Bombieri–Stepanov Character Sum (`Artin–Schreier on E`) & Complete Resolution of the `n ∣ m` Lang-Cocycle Gap

## Mission Statement

Extend Track 11's Bombieri–Stepanov engine from genus-1 untwisted elliptic curves and pure-abscissa slices to two milestones in Lean 4 (zero étale cohomology, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero warnings, strictly `[propext, Classical.choice, Quot.sound]`):

### Front 1 (PRIMARY): Twisted Elliptic Character Sum via Bombieri–Stepanov in Lean 4
For ANY prime $p \ge 5$, ANY smooth short Weierstrass elliptic curve $E : y^2 = x^3 + a x + b$ over $\mathbb{F}_p$ ($\Delta \ne 0$), and ANY $\xi, \eta \in \mathbb{F}_p$ with $\eta \ne 0$, consider the twisted elliptic Artin–Schreier character sum over every finite extension $K / \mathbb{F}_p$ of cardinality $|K| = p^m$:
$$S_m(\xi, \eta) := \sum_{(x, y) \in E_{\mathrm{aff}}(K)} \psi_p\!\left(\mathrm{Tr}_{K / \mathbb{F}_p}(\xi x + \eta y)\right).$$

1. **Concrete `ArtinSchreierEllipticRing` (`y² = x³ + ax + b, t^p - t = ξ x + η y + c`):**
   Represent $R_c := E_0[T] / (T^p - T - \gamma)$ via `AdjoinRoot` over $E_0 = \mathrm{EllipticCoordRing}(F, 1, a, b)$, where $\gamma = \xi X + \eta Y + c \in E_0$ ($\eta \ne 0$, ANY constant $c \in F$).
   - Prove `IsDomain R_c` (geometric irreducibility over ANY field $F$ of characteristic $p \ge 5$!) and exact `BombieriCurveRing F R_c` via the unique-residue pole-order degree $\mathrm{degInf}\!\left(\sum_{r=0}^{p-1} u_r T^r\right) = \max_r (p \cdot \mathrm{deg}_{E_0}(u_r) + 3 r)$ ($\gcd(3, p) = 1$).
   - Prove the exact Weierstrass non-gap set `nonGaps m = range (m + 1) \ asEllGaps p` (`asEll_nonGaps_eq_sdiff`, proving BOTH directions via `exists_degInf_eq_of_not_mem_asEllGaps` and `degInf_not_mem_asEllGaps`), exact gap count `g = 2p - 1` (`asEllGaps_card_eq`), exact largest gap `4p - 3 = 2g - 1` (`asEllGaps_max_eq`), Riemann–Roch lower bound `dim_F L(m) ≥ m + 1 - (2p - 1)` for all $m \in \mathbb{N}$ (`asEll_finrank_ge`), and exact eventual equality `dim_F L(m) = m + 1 - (2p - 1)` for all $m \ge 4p - 3$ (`asEll_finrank_eq_of_ge`).
2. **Artin–Schreier Galois Norm & Formal Power-Series Bézout Zero-Counting:**
   - Define the $\mathbb{F}_p$-automorphisms $\sigma_j(T) = T + j$ ($j \in \mathbb{F}_p$) and exact Galois norm $N_{R_c/E_0}(W) = \prod_{j \in \mathbb{F}_p} \sigma_j(W) \in E_0$, then $N_X(W) = \mathrm{normPoly}(N_{R_c/E_0}(W)) \in F[X]$ with exact degree $\deg_X(N_X(W)) = \mathrm{degInf}(W)$.
   - Prove Bézout distinct-affine-zero counting (`artinSchreier_bezout_zero_count`): for every nonzero $W \in R_c$ with $\mathrm{degInf}(W) \le d$, `#{P ∈ C_c(F) : W(P) = 0} ≤ d`, via explicit `PowerSeries F` local embeddings centered at every smooth affine point $(x_0, y_0, t_0)$ (both unramified $y_0 \ne 0$ and smooth 2-torsion $y_0 = 0$).
3. **Unconditional Bombieri–Stepanov Upper Bound, All-$m$ Additive Hilbert 90 (INCLUDING $p \mid m$!), & Complete Discharge of Fence 2:**
   - Apply `BombieriCurveRing.bombieri_stepanov_point_bound_any_genus` at $g = 2p - 1$ to obtain $|C_c(F)| \le Q^2 + (4p - 1) Q - 1$ for all $Q = p^k > g^2 + 3g + 1 = 4p^2 + 2p - 1$ (e.g. ALL $k \ge 3$!).
   - Prove exact additive Hilbert 90 over EVERY $K / \mathbb{F}_p$ ($|K| = p^m$, **INCLUDING $p \mid m$!**): choosing $\theta \in K$ with $\mathrm{Tr}_m(\theta) = 1$ (unconditionally surjective since $\deg(\sum_{i=0}^{m-1} X^{p^i}) = p^{m-1} < p^m$), the twists $C_{j, \theta} : t^p - t = \xi x + \eta y - j \theta$ ($j \in \mathbb{F}_p$) partition $E_{\mathrm{aff}}(K)$ with exact fiber multiplicity $p$ vs $0$, giving $\sum_j N_m(j) = p |E_{\mathrm{aff}}(K)|$ and $S_m(\xi, \eta) = p^{-1} \sum_j N_m(j) \psi_p(j)$.
   - Combine with Bombieri's genus-1 elliptic lower bound $|E_{\mathrm{aff}}(\mathbb{F}_{p^{2k}})| \ge p^{2k} - 3 p^k$ and `galois_twist_upper_to_charSum_and_lower` to obtain **100% unconditionally (zero étale cohomology, zero `L`-series!)**:
     $$\|S_{2k}(\xi, \eta)\| \le (4 p + 2)\, p^k \qquad \forall k \ge 3,$$
     completely discharging ALL five obligations of Track 11 Fence 2 for $S_m(\xi, \eta)$!
   - Feed straight into `bombieri_stepanov_langSheaf_master_assembly` to reduce the sharp $m = 1$ Weil bound $\|S_1(\xi, \eta)\| \le 4\sqrt{p}$ (and concretely the $\alpha = 0, \eta \ne 0$ slice of `HasLangSheafEllipticBound` on Bitcoin's `Secp256k1.G`!) **solely to Fence 1** (`L`-polynomiality of degree $\le 4$).

### Front 2 (BONUS): Complete Resolution of Track 11's `n ∣ m` Lang-Cocycle Gap for EVERY $m \ge 1$
Eliminate the `¬ n ∣ m` divisibility restriction in `Track11.lang_exact_sequence_of_not_dvd` completely:
- Prove (`langPt_q_surjective_over_algClosure`) that for EVERY smooth short Weierstrass curve $W / \mathbb{F}_p$ ($p \ge 5$, $\Delta \ne 0$), EVERY finite extension $K / \mathbb{F}_p$ ($|K| = q = p^m$, $m \ge 1$), and EVERY affine point $P_0 = (z, y_z) \in W(K)$ with **$y_z \ne 0$** (non-2-torsion), there exists $Q \in W(\overline{K})$ with $\mathrm{Frob}_q(Q) - Q = P_0$.
  - **Elementary $2q < 2q + 1$ proof:** $U_{z, q}(Y) = H(Y)(H(Y)^{(q-1)/2} + 1)^2 - (z + Y^q + Y)(Y^q - Y)^2 \in K[Y]$ is monic of exact degree $2q + 1$. Every $x \in K$ has root multiplicity $\le 2$ in $U_{z, q}$ unless $H(x)$ is a non-square and $(3x^2 + a)^2 = 4 H(x)(z + 2x)$ (which already produces an explicit doubling solution $Q = (x, \pm\sqrt{H(x)}) \in W(\overline{K})$). Otherwise $\sum_{x \in K} \mathrm{mult}_x(U_{z, q}) \le 2q < 2q + 1$, forcing a root $Y \in \overline{K} \setminus K$ ($Y^q \ne Y$), which lifts algebraically to $Q = (Y, y_z / R) \in W(\overline{K})$ with $\mathrm{Frob}_q(Q) - Q = P_0$.
- Restricting $P_0$ to the base-field image $W(\mathbb{F}_p) \hookrightarrow W(K)$ and descending $P := \mathrm{Frob}_p(Q) - Q \in W(K)$ with $\mathrm{Tr}_m(P) = P_0$ proves (`lang_exact_sequence_all_m`), for EVERY smooth ($\Delta \ne 0$) curve $W / \mathbb{F}_p$ of odd prime order $n \ge 3$ and **EVERY $m \ge 1$ (INCLUDING ALL $n \mid m$ AND $p \mid m$)** (and concretely on Bitcoin's `secp256k1` in `secp256k1_lang_exact_sequence_all_m`):
  1. `im(Tr_m) = W(𝔽_p)` (surjective!),
  2. `im(L) = ker(Tr_m)` (EXACT!),
  3. Exact coset-twisted fiber count `n` vs `0` using lifts $R(P_0) \in W(K)$ with $\mathrm{Tr}_m(R(P_0)) = \iota(P_0)$, and exact Lang-character Fourier decomposition!

## Honest Walls vs. Fences
- **Discharged Unconditionally in Track 16:**
  - All 5 obligations of Track 11 Fence 2 for the twisted elliptic Artin–Schreier sum $S_m(\xi, \eta)$ ($\eta \ne 0$), across ALL $k \ge 3$ (including $p \mid 2k$).
  - Track 11's `n ∣ m` Lang-cocycle extension-degree gap across ALL $m \ge 1$ (including $n \mid m$ and $p \mid m$).
- **Remaining Fences (Explicitly Isolated):**
  - **Fence 1 (`L`-polynomiality of degree $\le 4$ for $S_m(\xi, \eta)$):** still required to descend $\|S_{2k}(\xi, \eta)\| \le (4p + 2) p^k$ to the sharp $m = 1$ bound $\|S_1(\xi, \eta)\| \le 4\sqrt{p}$ (constructing the elliptic Artin–Schreier `L`-polynomial of degree $4$ via divisor Riemann–Roch / Swan conductor on $E$).
  - **Higher-rank Lang + Artin–Schreier covers (`α ≠ 0` on `E`, and `G4` on `C_c`):** now have exact all-$m$ Lang coset fibers (`Front 2`), while still requiring their own `BombieriCurveRing` instances (combining `U_z, B_z` / Lang isogeny coordinates with `ArtinSchreierEllipticRing`) plus `L`-polynomiality.
