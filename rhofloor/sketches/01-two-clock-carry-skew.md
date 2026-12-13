# Sketch 01 — The Two-Clock Law *(Dual-Modulus Carry Skew)*

- **Status:** `TESTING` (Eraser Test queued in `tools/rhofloor-miner toy-eraser`)
- **Target Barrier:** Superlinear Boolean circuit size ($\gg 3n$) and super-logarithmic carry-reconciliation depth for `secp256k1` scalar multiplication $k \mapsto k \cdot G$ and inversion $P \mapsto k$.
- **Origin:** `RhoFloor` homegrown conjecture.

---

## 1. Intuition

Bitcoin's `secp256k1` runs on **two incompatible modular clocks** simultaneously:

1. **The Coordinate Clock (Base Field $\mathbb{F}_p$):** Every affine coordinate $(x, y)$ wraps modulo
   $$p = 2^{256} - 2^{32} - 977,$$
   a sparse pseudo-Mersenne prime with a clean binary carry structure.
2. **The Group Clock (Scalar Field $\mathbb{F}_n$):** Scalar multiplication $k \mapsto k \cdot G$ wraps modulo
   $$n = \text{0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141},$$
   a completely different 256-bit prime whose lower 128 bits are dense and unstructured (via Hasse's bound, $|p + 1 - n| \approx 2^{128}$).
3. **The Wire Clock (Base $2^b$):** A Boolean circuit computes strictly in $\mathbb{F}_2$ (mod $2$) with binary carries!

In `ConcreteCircuitPush1..8`, local gate elimination treats $k \mapsto k \cdot G$ as an opaque truth table and hits a hard saturation wall around $516$ ($B_2$) / $784$ ($U_2$). It completely ignores the fact that **any** circuit mapping scalars $k \in \mathbb{Z}_n$ to coordinates $(x, y) \in \mathbb{F}_p^2$ (or inverting it) must continuously translate across **three incompatible moduli**: $2$, $p$, and $n$.

---

## 2. Conjectured Law (Pencil Statement)

Let $E_p : y^2 = x^3 + 7 \pmod p$ be a prime-order elliptic curve with $n = |E_p(\mathbb{F}_p)| \ne p$ and $b = \lceil \log_2 p \rceil$. Consider the **Cross-Clock Transfer Map**
$$F_{E_p} : \mathbb{Z}_n \to \mathbb{F}_p, \qquad F_{E_p}(k) = x(k \cdot G)$$
and its inverse $F_{E_p}^{-1}$ (from compressed points to scalars).

Define the **Cross-Clock Character Discrepancy** between additive characters of $\mathbb{Z}_2^b$ (Walsh–Hadamard), $\mathbb{Z}_p$ (coordinate characters), and $\mathbb{Z}_n$ (scalar characters):
$$\Delta_{\text{clock}}(E_p) := \max_{\substack{\alpha \in \mathbb{F}_2^b \setminus \{0\} \\ \beta \in \mathbb{F}_2^b \setminus \{0\}}} \left|\frac{1}{n} \sum_{k=1}^{n-1} (-1)^{\langle \alpha, \text{bits}(k)\rangle \oplus \langle \beta, \text{bits}(x(k \cdot G))\rangle}\right|,$$
and similarly the **Cross-Clock Fourier Mixing Energy** (measuring how rapidly bit-level carries spread across bit positions when composing $+1 \pmod n$ with $+1 \pmod p$):
- **Conjecture 1A (Clock-Skew Non-Separability):** Unlike any single-clock affine map $k \mapsto a k + b \pmod p$ — whose bit-transition graph has bounded carry-chain rank ($O(1)$ states across any bit-position cut $j \mid j+1$) — the elliptic cross-clock map $F_{E_p}$ exhibits **near-maximal bit-cut rank** $\text{rank}_{\mathbb{F}_2}(M_{j \mid j+1}) = \Omega(2^{\min(j, b-j)})$ across *every* bit boundary $j$, strictly separating it from single-clock modular arithmetic by an exponential factor in cut-width!
- **Conjecture 1B (Two-Clock Carry Potential — The Symbolic Law We Want):** If a Boolean circuit $C$ computes a bijection $\Phi : \mathbb{Z}_n \to \mathbb{F}_p$ whose **additive-shift derivative** $k \mapsto \Phi(k+1 \bmod n) - \Phi(k) \pmod p$ has high cross-clock discrepancy (specifically, no low-degree / low-rank approximation simultaneously in the $\mathbb{Z}_n$-Fourier and $\mathbb{Z}_2^b$-Walsh bases), then every circuit computing $\Phi$ must pay superlinear gate-times-cut-width cost — *not* from local input sensitivity, but from the forced non-alignment between the carry-automaton of $\bmod\, n$ and the carry-automaton of $\bmod\, p$.

---

## 3. Compass Test (Anti-Natural-Proofs Check)

Does this law pass the Razborov–Rudich Compass Test?

- **Warning / Nuance!** Conjecture 1A alone (high bit-cut rank and small $\Delta_{\text{clock}}$) **also holds for a random permutation**! That means a *purely statistical* bound on $\Delta_{\text{clock}}$ or bit-cut rank is **large** — it would be a Natural Property if used directly against general circuits!
- **How to Make It Pass the Compass Test (The Key Twist!):**
  The **non-natural** part of the Two-Clock Law is NOT merely *"$\Delta_{\text{clock}}$ is small"* — it is the **algebraic law tying the two clocks together**:
  1. $F_{E_p}(k + 1)$ is determined from $F_{E_p}(k)$ by a **degree-3 rational function over $\mathbb{F}_p$** (the chord-and-tangent addition law), so $F_{E_p}$ is **ultra-simple** in the *group* basis (a single shift $k \mapsto k+1$ corresponds to a fixed degree-3 rational automorphism over $\mathbb{F}_p$), YET
  2. Its bit-level carry dynamics are simultaneously constrained by **exact periodicity $n$** vs. **coordinate modulus $p$** (where $\gcd(p, n) = 1$, and for anomalous curves $n = p$ Smart's attack collapses ECDLP into polynomial time!!).
- **STOP AND NOTICE THAT!**
  **Smart's Attack (1999) is the ultimate empirical proof that the Two-Clock mismatch is REAL:**
  - When **$n = p$** (anomalous curve — **ONE clock!**), ECDLP collapses to $O(\log p)$ field operations via the $p$-adic lift!
  - When **$n \ne p$** (standard prime-order curve like `secp256k1` — **TWO clocks!**), the $p$-adic lift breaks because the kernel of reduction mod $p$ has order $p$ instead of $n$!
  - **Refined Compass-Passing Thesis:** Any genuine Two-Clock Law MUST visibly **collapse or degenerate on anomalous curves ($n = p$)** while staying **non-zero on non-anomalous curves ($n \ne p$)**! That gives us an *extraordinary* sanity check: if our conjectured invariant doesn't distinguish $n = p$ from $n \ne p$, erase it!

---

## 4. Eraser Test Plan (`tools/rhofloor-miner toy-eraser`)

Across a ladder of toy `secp256k1`-shaped curves $y^2 = x^3 + 7 \pmod p$ ($p \equiv 1 \pmod 3$, prime order $n$, plus at least one **anomalous curve $n = p$** of the form $y^2 = x^3 + b \pmod p$ for the Smart-attack control!), measure and compare against **Single-Clock Affine ($k \mapsto ak+b \bmod p$)** and **Random Permutations**:

1. **Cross-Clock Walsh–Hadamard Discrepancy** $\Delta_{\text{clock}}$ and spectral entropy.
2. **Bit-Boundary Cut Rank** (exact $\mathbb{F}_2$-rank and $\mathbb{R}$-rank of the $2^j \times 2^{b-j}$ truth/transition matrix across every bit split $j \mid j+1$).
3. **Carry-Automaton State Complexity:** exact number of distinct residual functions $x_{\text{high}} \mapsto F(x_{\text{low}}, x_{\text{high}})$ across bit splits (Myhill–Nerode width — small $O(1)$ for single-clock addition, how large for $E_p$ vs. anomalous $n=p$ vs. random?).
4. **Anomalous ($n = p$) vs. Non-Anomalous ($n \ne p$) Comparison:** Does ANY Boolean / Fourier / carry-automaton / algebraic invariant cleanly separate $n = p$ from $n \ne p$ at toy sizes ($b = 5..11$ bits)?

### Survival Criteria
- **Survives to Revision/Lean** if we find a crisp, non-large algebraic/carry invariant that cleanly separates $n \ne p$ from *both* single-clock affine maps AND anomalous ($n = p$) curves (or shows a sharp structural law on $p$-adic lift obstruction).
- **Erase / Pivot** if Boolean bit-level measurements of $n = p$ and $n \ne p$ are statistically indistinguishable from random permutations (which would prove the Two-Clock gap lives strictly at the *algebraic / $p$-adic* level, not raw bit-cut width!).
