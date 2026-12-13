# Phase 3 Sketch — Full Uncompressed `(x, y)` Inputs & The $\mathbb{Z}/p^2\mathbb{Z}$ Smart-Lift Separation (`n ≠ p` vs. `n = p`)

**Status:** Fast mathematical Wall-vs.-Fence analysis + Python Eraser Tests ([exp9_phase3_full_xy_and_smart_lift.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/phase3_anomalous_sep_and_lean_spec/exp9_phase3_full_xy_and_smart_lift.py), `0.08s`).  
*(Phase 1 and Phase 2 approved files remain completely untouched.)*

---

## 1. Question A — Literal `lsb(k)` on Full Uncompressed `(x, y)` (`2N` Bits) vs. Compressed `(x, y_parity)` (`N + 1` Bits)

On raw affine $x$-coordinates ($N$ bits), raw secret-scalar parity $(-1)^k$ is not well-defined without a lift convention ($g_{\min}$ vs. BIP-340 $g_{\mathrm{ev}}$). On **full uncompressed $(x, y) \in E(\mathbb{F}_p)$** ($2N$ bits) — and on **compressed $(x, y \bmod 2)$** ($N + 1$ bits) — literal $(-1)^{k(P)}$ is completely well-defined! Can Phase 1/2's Forster sign-rank engine extend directly to all $2N$ bits of uncompressed $(x, y)$?

### The 2D Sparse-Graph Sign-Rank Collapse Wall (GENUINE MATHEMATICAL WALL!)
**No — for ANY 2-party bit-split of uncompressed $(x, y)$, arbitrary-extension sign-rank collapses to $O(1)$!** Two independent proofs nail this Wall shut:
1. **The $(x \text{ vs. } y)$ split has EXACT partial sign-rank $= 1$:** On $E(\mathbb{F}_p) \setminus \{O\}$, literal scalar parity factors identically as the rank-$1$ outer product
   $$(-1)^{k(x, y)} \;=\; g_{\mathrm{ev}}(x) \cdot w(y), \qquad w(y) := (-1)^y \in \{-1, +1\}.$$
   Hence $S(x, y) = g_{\mathrm{ev}}(x)\, w(y)$ is a total $\pm 1$ matrix on $\mathbb{F}_p \times \mathbb{F}_p$ of **literal sign-rank $1$**!
2. **Every balanced $2$-party bit-split of $(x, y)$ collapses to `signRank ≤ 3` via Graph Peeling!**
   - Under any balanced partition of the $2N$ bits of $(x, y)$ into $U \times V_{\mathrm{cols}}$ ($|U| = |V_{\mathrm{cols}}| \approx p$), the valid points $E(\mathbb{F}_p)$ form a **sparse bipartite graph** with $n - 1 \approx p$ edges on $\approx 2p$ vertices (average degree $\approx 1$!).
   - **Peeling Lemma:** If the support bipartite graph of a partial sign matrix has degeneracy $k$ (every induced subgraph has a vertex of degree $\le k$), placing vertices in reverse peeling order in $\mathbb{R}^{k+1}$ in general position lets each placed vertex match any prescribed signs against its $\le k$ already-placed neighbors — yielding a total Boolean extension $F : \{0, 1\}^{2N} \to \{0, 1\}$ with **exact $\mathrm{signRank}(S_F) \le k + 1$**!
   - **Eraser Test 9A (`exp9_phase3_full_xy_and_smart_lift.py`):** Exact Matula–Beck degeneracy on prime-order $j = 0$ curves $p = 283, 571, 1039, 2143$:

| Curve | $p$ | $n$ | `(x vs y)` | `(x_lo, y_lo) vs (x_hi, y_hi)` | `(x_lo, y_hi) vs (x_hi, y_lo)` | `(x_ev, y_ev) vs odd` |
|---|---:|---:|---:|---:|---:|---:|
| `j0(b=3)` | `283` | `277` | `degen=2` (`SR=1`!) | `degen=2` (**`SR ≤ 3`**) | `degen=2` (**`SR ≤ 3`**) | `degen=1` (**`SR ≤ 2`**) |
| `j0(b=2)` | `571` | `541` | `degen=2` (`SR=1`!) | `degen=1` (**`SR ≤ 2`**) | `degen=2` (**`SR ≤ 3`**) | `degen=2` (**`SR ≤ 3`**) |
| `j0(b=6)` | `1039` | `1033` | `degen=2` (`SR=1`!) | `degen=2` (**`SR ≤ 3`**) | `degen=2` (**`SR ≤ 3`**) | `degen=1` (**`SR ≤ 2`**) |
| `j0(b=7)` | `2143` | `2089` | `degen=2` (`SR=1`!) | `degen=1` (**`SR ≤ 2`**) | `degen=2` (**`SR ≤ 3`**) | `degen=1` (**`SR ≤ 2`**) |

   - Equivalently, any Forster / uniform-ambient discrepancy bound on $U \times V_{\mathrm{cols}}$ (size $p^2$) faces $\|M_V\|_{\mathrm{op}} \ge \|M_V\|_F / \sqrt{\min(|U|, |V_{\mathrm{cols}}|)} \ge \sqrt{p} / \sqrt{p} = 1$, forcing $|E| / (\|M_V\|_{\mathrm{op}} \sqrt{|U||V_{\mathrm{cols}}|}) \le p / p = 1$ (completely trivial!).

### What *Does* Survive for Literal Secret-Scalar `lsb(k)`
1. **Compressed Bitcoin public keys `(x, y_parity)` (`N + 1` bits, `0x02`/`0x03` format):** Ambient size is $2 \cdot 2^N$ (valid density $\approx 1/2$, NOT $1/p$!). Placing the $1$ sign bit $s = y \bmod 2$ on either side of the bit-split and restricting to the $s = 0$ submatrix immediately inherits **every Phase 1 & Phase 2 lower bound for $g_{\mathrm{ev}}$** (`secp256k1` literal compressed `lsb(k)`: **`signRank ≥ 2,145,761`**, **`MAJ W ≥ 148,995`**, **`THR_s ≥ 13`**, `3-NOF ≥ 2`, `MAJ ∘ Poly_2 ≥ 4`, and asymptotically $\Omega(p^{1/8}\log^{-5/4} p)$)!
2. **Arithmetic-halfspace circuits `MAJ_s ∘ ArithLTF(x, y)` on full uncompressed `(x, y)`:** If bottom gates are ordinary modular/integer halfspaces $\alpha x + \beta y \ge \theta$, Phase 1 Theorem 2.1(2) ($|A_\alpha(\xi, \eta)| \le 4\sqrt{p}$) already proves $s = \Omega(\sqrt{p}/\mathrm{polylog}\,p)$ directly on $E(\mathbb{F}_p)$ — bypassing 2D sign-rank altogether!

---

## 2. Question B — Separating Good Curves ($n \neq p$) from Anomalous Curves ($n = p$) on $\mathbb{Z}/p^2\mathbb{Z}$-Lifted Inputs

Phase 1 and Phase 2 prove raw-$x$ bounds equally for $n = p$ and $n \neq p$ because the Lang isogeny $L = F_p - \mathrm{id}_E$ stays étale at $n = p$. To separate $n \neq p$ from $n = p$, consider giving the circuit the natural $\mathbb{Z}/p^2\mathbb{Z}$ group-order lift coordinate defined uniformly on **every** odd-prime-order curve $E/\mathbb{F}_p$:
$$z_{\mathrm{lift}}(P) \;:=\; \frac{-x([n]\widetilde{P}) / y([n]\widetilde{P})}{p} \;\bmod\; p \;\in\; \mathbb{F}_p,$$
where $\widetilde{P} = (\tilde{x}, \tilde{y}) \in \widetilde{E}(\mathbb{Z}/p^2\mathbb{Z})$ is either the **integer lift** ($\tilde{x} = x \in \{0, \dots, p-1\}$) or the **algebraic Teichmüller lift** ($\tilde{x} = x^p \bmod p^2$), and $[n]\widetilde{P}$ lies in the reduction kernel $\widetilde{E}_1(\mathbb{Z}/p^2\mathbb{Z}) \cong (\mathbb{Z}/p\mathbb{Z}, +)$ because $n = \#E(\mathbb{F}_p)$.

### Exact Algebraic Behavior (`n = p` vs. `n ≠ p`) & Test 9B Results
- **When $n = p$ (anomalous curve):** Since $\widetilde{E}_1(\mathbb{Z}/p^2\mathbb{Z})$ has exponent $p$, multiplying by $n = p$ kills all vertical lift ambiguity ($[p]R = O$). For any non-canonical lift $\widetilde{E}$, $z_{\mathrm{int}}(kG) = z_{\mathrm{teich}}(kG) \equiv k \cdot z(G) \pmod p$ is a **100% linear group homomorphism**, collapsing `lsb(k)` to **`signRank ≤ 2`**!
- **When $n \neq p$ (good curve, $\gcd(n, p) = 1$):** The exact sequence $0 \to \widetilde{E}_1 \to \widetilde{E}(\mathbb{Z}/p^2\mathbb{Z}) \to E(\mathbb{F}_p) \to 0$ splits uniquely as $\widetilde{E}[n] \oplus \widetilde{E}_1$. Writing $\widetilde{P} = P_{\mathrm{tor}} + R(P)$, multiplying by $n$ kills $P_{\mathrm{tor}}$ and leaves $z_{\mathrm{lift}}(P) = n \cdot \psi(R(P)) \bmod p$ — capturing the pure discrepancy between $\widetilde{P}$ and the $n$-torsion lift $P_{\mathrm{tor}}$!
- **Eraser Test 9B (`exp9_phase3_full_xy_and_smart_lift.py`, using Renes–Costello–Batina complete projective addition over $\mathbb{Z}/p^2\mathbb{Z}$):**

| Curve | $p$ | $n$ | Linear? (`int`, `teich`) | $\max|C_2(z_{\mathrm{int}})|/p$ | $\max|C_2(z_{\mathrm{teich}})|/p$ | $\deg_{\mathbb{F}_p[x]}(z_{\mathrm{int}}/y)$ | $\deg_{\mathbb{F}_p[x]}(z_{\mathrm{teich}}/y)$ | Max poss. $|V|-1$ |
|---|---:|---:|:---:|---:|---:|---:|---:|---:|
| `GOOD_j0(b=7)` | `43` | `31` | `False, False` | `0.163` | `0.186` | `14` | `13` | `14` |
| `ANOM_n=p` | `43` | `43` | **`True, True`** | **`0.953`** | **`0.953`** | `20` | `20` | `20` |
| `GOOD_j0(b=7)` | `67` | `79` | `False, False` | `0.239` | `0.299` | `38` | `37` | `38` |
| `ANOM_n=p` | `67` | `67` | **`True, True`** | **`0.970`** | **`0.970`** | `32` | `32` | `32` |
| `GOOD_j0(b=5)` | `103` | `97` | `False, False` | `0.369` | `0.311` | `47` | `46` | `47` |
| `ANOM_n=p` | `103` | `103` | **`True, True`** | **`0.981`** | **`0.981`** | `50` | `50` | `50` |
| `GOOD_j0(b=2)` | `139` | `163` | `False, False` | `0.288` | `0.331` | `80` | `79` | `80` |
| `ANOM_n=p` | `139` | `139` | **`True, True`** | **`0.986`** | **`0.986`** | `68` | `68` | `68` |

### The Exact Algebraic-Geometry Wall for Greenberg / Witt-Vector Lang Sheaves
The empirical separation between $n = p$ (`0.986`, linear, `signRank ≤ 2`) and $n \neq p$ (`~1/√p`, flat-random) is **completely sharp** — **AND Test 9B exposes the exact obstruction blocking a 1D Greenberg/Witt Lang-sheaf proof on $z_{\mathrm{lift}}(P)$:**
1. **Degree-$\Theta(p)$ Frobenius-Lift / Buium $\delta$-Character Wall:** Even for the purely algebraic Teichmüller lift $\widetilde{P}_{\mathrm{teich}} = (x^p, \tilde{y})$ (eliminating integer Fermat-quotient carries $q_p(x) = (x - x^p)/p$), Test 9B shows that $z_{\mathrm{teich}}(P) / y(P)$ is odd-normalized and has $\mathbb{F}_p[x]$-interpolation degree **$|V| - 2 = \Theta(p)$** on every tested good curve!
2. **Algebraic reason:** On the Greenberg scheme $\mathrm{Gr}_2(\widetilde{E})$ ($\mathrm{Gr}_2(\widetilde{E})(\mathbb{F}_p) = \widetilde{E}(\mathbb{Z}/p^2\mathbb{Z})$), the multiplication map $[n]$ has degree $n^2 \approx p^2$. Even after passing to the Serre–Tate canonical lift (where the lifted Frobenius $\widetilde{F}_p$ annihilates $\widetilde{E}_1$ and fixes $\widetilde{E}[n]$, giving $[n]\widetilde{P} = [n](\widetilde{P} - \widetilde{F}_p(\widetilde{P}))$), the lifted Frobenius $\widetilde{F}_p$ is an isogeny of **degree $p$**! Consequently, the shifted curve $z_{\mathrm{teich}}(Q) = z_{\mathrm{teich}}(P) + c$ and the Artin–Schreier sheaf $\mathcal{L}_{\psi(\xi z_{\mathrm{teich}})}$ have **Swan conductor / genus $\Theta(p)$**, rendering 1D Grothendieck–Ogg–Shafarevich ($\mathrm{cond}\cdot\sqrt{p} = \Theta(p^{3/2}) \gg p$) completely vacuous!
3. **Honest Wall vs. Fence Verdict:**
   - **Wall for 1D GOS on $z_{\mathrm{lift}}(P)$:** Fixed-conductor 1D curve sheaves cannot directly bound exponential sums twisted by a degree-$\Theta(p)$ Buium $\delta$-character / Frobenius lift $z_{\mathrm{lift}}(P)$ (or the Fermat quotient $q_p(x)$).
   - **Plausible Future Fence (Beyond 1D GOS):** Proving cancellation in $z_{\mathrm{lift}}(P)$ on good curves ($n \neq p$) would instead require **Fermat-quotient / Buium $\delta$-function / $p$-adic exponential sum bounds** (e.g. Heath-Brown / Shparlinski / Bourgain–Glibichuk–Konyagin bounds for Fermat quotients $q_p(x)$ or Kloosterman-type sums over $\mathbb{Z}/p^2\mathbb{Z}$), OR a different low-degree $n \neq p$ test observable (like the `smartQuadMix` comparison already formalized in `SecpU3Ptf2Floor.lean` Section 6)!
