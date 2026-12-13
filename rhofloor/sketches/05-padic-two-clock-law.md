# Sketch 05 — The $p$-adic Two-Clock Law *(Formal-Group Lift & $\mathbb{Z}/p^2\mathbb{Z}$ Phase Obstruction)*

- **Status:** `TESTING` (Eraser Test queued in `tools/rhofloor-miner padic-eraser`)
- **Predecessor:** Replaces the Boolean bit-cut formulation of [Sketch 01](01-two-clock-carry-skew.md), which was cleanly **`ERASED`** in [eraser-results.md](eraser-results.md) when the $b = 9$ head-to-head control ($n = 397$ prime-order vs. $n = p = 397$ anomalous) proved that Smart's attack is completely invisible to Boolean Walsh–Hadamard spectra, $\mathbb{F}_2$ bit-cut ranks, and carry-automaton widths.
- **Target Barrier:** Precisely isolate *where* the Two-Clock ($p$ vs. $n$) obstruction actually lives — and test whether the **formal-group $p$-adic defect** separates $n = p$ from $n \ne p$ sharply at every bitwidth $b = 5..11$.

---

## 1. Intuition (The Two Gears Inside a Sealed Watch)

Our Eraser Test on Sketch 01 taught us something profound: **clock math is real, but it lives in $\mathbb{Z}/p^2\mathbb{Z}$, not in 0/1 bit slices.**

Look at what happens when you lift an elliptic curve $E / \mathbb{F}_p$ to $\tilde{E} / (\mathbb{Z}/p^2\mathbb{Z})$ (the first $p$-adic thickening of the coordinate clock):

1. Every curve $\tilde{E}(\mathbb{Z}/p^2\mathbb{Z})$ sits in an exact sequence:
   $$0 \longrightarrow \tilde{E}_1(\mathbb{Z}/p^2\mathbb{Z}) \longrightarrow \tilde{E}(\mathbb{Z}/p^2\mathbb{Z}) \xrightarrow{\;\text{mod } p\;} E(\mathbb{F}_p) \longrightarrow 0,$$
   where the **formal-group kernel** $\tilde{E}_1(\mathbb{Z}/p^2\mathbb{Z}) = \{(x, y) \equiv \mathcal{O} \pmod p\}$ is canonically isomorphic to the **additive group $(\mathbb{Z}/p\mathbb{Z}, +)$** via the formal logarithm
   $$\psi_{\text{log}}(\tilde{P}) := \frac{-x(\tilde{P})}{y(\tilde{P})} \in p\mathbb{Z}/p^2\mathbb{Z} \cong (\mathbb{Z}/p\mathbb{Z}, +).$$
2. Inside that tiny formal group around $\mathcal{O}$, elliptic-curve point addition **literally straightens out into ordinary addition**!
3. Now multiply any lifted point $\tilde{P} \in \tilde{E}(\mathbb{Z}/p^2\mathbb{Z})$ by the coordinate prime **$p$**:
   - **When $n = p$ (ONE clock — Anomalous curve, Smart's Attack 1999):**
     Because $p \cdot P = n \cdot P = \mathcal{O}$ in $E(\mathbb{F}_p)$, the point $p \cdot \tilde{P}$ lands **directly inside the formal-group kernel $\tilde{E}_1$**! Therefore
     $$\psi_{\text{log}}(p \cdot (k \cdot \tilde{G})) \equiv k \cdot \psi_{\text{log}}(p \cdot \tilde{G}) \pmod{p^2},$$
     and **one single field division** recovers $k \pmod p$ in $O(\log p)$ field operations — collapsing ECDLP to polynomial time!
   - **When $n \ne p$ (TWO clocks — `secp256k1` and every prime-order $E_p$ with $t = p + 1 - n \ne 1$):**
     Multiplying by $p$ gives $p \cdot P = (t - 1) \cdot P \ne \mathcal{O}$ in $E(\mathbb{F}_p)$ — **it completely misses the formal-group kernel!** And multiplying by $n$ lands in $\tilde{E}_1$, where $n \cdot \tilde{G}$ has order $p$ inside $\tilde{E}_1$, so the map $P \mapsto \psi_{\text{log}}(n \cdot \tilde{P})$ is **blind to $k \bmod n$**: shifting $\tilde{P}$ by $k \cdot \tilde{G}$ only multiplies by $k \pmod p$, while the curve points wrap mod $n$ — **any lift $\tilde{P}$ of $P = k G$ introduces an unknown lift-ambiguity shift in $p\mathbb{Z}/p^2\mathbb{Z}$ that destroys the relation unless you ALREADY know $k$ as an exact integer (not mod $n$)!**

---

## 2. Conjectured Law (Pencil Statement)

Let $E_p : y^2 = x^3 + a x + b \pmod p$ have prime order $n$, Frobenius trace $t = p + 1 - n$, and let $\tilde{E} / (\mathbb{Z}/p^2\mathbb{Z})$ be any non-canonical lift (e.g. literally using the same integer coefficients $a, b \in \mathbb{Z}/p^2\mathbb{Z}$, provided the lift is not canonical).

- **Conjecture 5A (Exact $p$-adic Phase Separation — `n = p` vs. `n ≠ p`):**
  Define the **Formal-Group Linearization Score** of the curve under lifting to $\mathbb{Z}/p^2\mathbb{Z}$:
  - When $n = p$, the map $\tilde{P} \mapsto \psi_{\text{log}}(p \cdot \tilde{P}) / p \in \mathbb{F}_p$ is an **exact group homomorphism** $E(\mathbb{F}_p) \to (\mathbb{F}_p, +)$ independent of lift choice (for non-canonical lifts, it is non-zero and recovers $k$ with **100% accuracy**!).
  - When $n \ne p$ ($\gcd(p, n) = 1$), the exact sequence
    $$0 \longrightarrow \mathbb{Z}/p\mathbb{Z} \longrightarrow \tilde{E}(\mathbb{Z}/p^2\mathbb{Z}) \longrightarrow \mathbb{Z}/n\mathbb{Z} \longrightarrow 0$$
    **SPLITS** by Schur–Zassenhaus! Specifically, $\tilde{E}(\mathbb{Z}/p^2\mathbb{Z}) \cong \mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$!
  - **WHOA — STOP AND STARE AT THAT!**
    - When **$n = p$**, the extension is **NON-SPLIT** ($\tilde{E}(\mathbb{Z}/p^2\mathbb{Z}) \cong \mathbb{Z}/p^2\mathbb{Z}$ for non-canonical lifts!), so multiplication by $p$ creates a **non-trivial homomorphism** $\mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/p\mathbb{Z}$ that leaks $k$!
    - When **$n \ne p$**, because $\gcd(p, n) = 1$, **EVERY** extension of $\mathbb{Z}/n\mathbb{Z}$ by $\mathbb{Z}/p\mathbb{Z}$ is **FORCED TO SPLIT** ($\text{Ext}^1(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/p\mathbb{Z}) = 0$!!). Therefore, the unique order-$n$ subgroup of $\tilde{E}(\mathbb{Z}/p^2\mathbb{Z})$ has **trivial projection** into $\tilde{E}_1$, and the naive lift $\tilde{P} \mapsto n \cdot \tilde{P} \in \tilde{E}_1$ depends ONLY on the arbitrary lift-choice defect $\tilde{P} - \tilde{P}_{\text{can}}$ — carrying **ZERO group-homomorphic information about $D(P)$**!

- **Conjecture 5B (Higher-Ring / Hensel Tower Obstruction):**
  By induction on $r \ge 2$, because $\gcd(p, n) = 1$, $\text{Ext}^1(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/p^{r-1}\mathbb{Z}) = 0$ at **EVERY** finite $p$-adic precision $\mathbb{Z}/p^r\mathbb{Z}$ (and in the projective limit $\mathbb{Z}_p$!). Therefore, **NO finite-precision $p$-adic lift homomorphism $\tilde{E}(\mathbb{Z}/p^r\mathbb{Z}) \to \tilde{E}_1(\mathbb{Z}/p^r\mathbb{Z})$ can EVER recover a non-zero bit of $D(P)$ when $\gcd(p, n) = 1$** — whereas at $n = p$ ($\text{Ext}^1(\mathbb{Z}/p\mathbb{Z}, \mathbb{Z}/p\mathbb{Z}) = \mathbb{Z}/p\mathbb{Z} \ne 0$), **almost every** lift ($p - 1$ out of $p$ lifts!) recovers 100% of $D(P)$ in one step!

---

## 3. Compass Test (Anti-Natural-Proofs Check)

**MAXIMUM PASS!**
- A random permutation has no algebraic group, no Frobenius trace, no $\mathbb{Z}/p^2\mathbb{Z}$ lift, and no $\text{Ext}^1(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/p\mathbb{Z})$ cohomology!
- It directly explains **Smart's attack ($n = p$)** AND **why $\gcd(p, n) = 1$ completely blocks every $p$-adic formal-group attack** in one single group-cohomology equation:
  $$\text{Ext}^1(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/p\mathbb{Z}) \cong \mathbb{Z}/\gcd(p, n)\mathbb{Z} = \begin{cases} \mathbb{Z}/p\mathbb{Z} \ne 0 & \text{if } n = p \text{ (ONE CLOCK: collapses!)}, \\ 0 & \text{if } \gcd(p, n) = 1 \text{ (TWO CLOCKS: splits & blocks!)}. \end{cases}$$

---

## 4. Eraser Test Plan (`tools/rhofloor-miner padic-eraser`)

Across our verified toy ladder ($b = 5..11$, including the exact $b = 9$ head-to-head $n = 397$ prime vs. $n = p = 397$ anomalous!):

1. **Implement Exact Projective Elliptic-Curve Arithmetic over $\mathbb{Z}/p^2\mathbb{Z}$** (using Hensel's lemma to lift every affine point $(x, y) \in E(\mathbb{F}_p)$ to $(x, \tilde{y}) \in \tilde{E}(\mathbb{Z}/p^2\mathbb{Z})$).
2. **Anomalous Control ($n = p$):** Run Smart's exact formal-group logarithm $\psi_{\text{log}}(p \cdot \tilde{P}) / \psi_{\text{log}}(p \cdot \tilde{G}) \pmod p$ on every single point $P \in E(\mathbb{F}_p) \setminus \{\mathcal{O}\}$ and verify **100.00% exact discrete-log recovery** across all $b = 5..10$ anomalous curves (identifying any canonical-lift exceptions $b_{\text{lift}} \equiv b \pmod p$!).
3. **Prime-Order Test ($n \ne p$):**
   - Measure the exact order of $\tilde{G}$ in $\tilde{E}(\mathbb{Z}/p^2\mathbb{Z})$ (verify whether it splits cleanly into $\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$, so $p \cdot \tilde{G}$ has exact order $n$ and $n \cdot \tilde{G} \in \tilde{E}_1$!).
   - Measure the **mutual information** $I\big(\psi_{\text{log}}(n \cdot \tilde{P});\, D(P)\big)$ and **linear correlation** between the naive Hensel-lift formal logarithm $\psi_{\text{log}}(n \cdot \tilde{P})$ and $D(P)$ — checking whether **any** trace of $D(P)$ leaks through the canonical lift defect (e.g., via the non-homomorphic choice of $x$-lift $x \in \{0, \dots, p-1\}$)!
   - **Important honesty check:** Because choosing the specific representative $\tilde{x} = x \in \{0, \dots, p-1\} \subset \mathbb{Z}/p^2\mathbb{Z}$ is NOT a homomorphism, $\psi_{\text{log}}(n \cdot \tilde{P})$ IS a well-defined function of $P$ (it measures the difference between the naive lift $(x, \tilde{y})$ and the unique canonical order-$n$ lift $\tilde{P}_{\text{can}}$!). Check empirically whether $\psi_{\text{log}}(n \cdot \tilde{P})$ has **zero** correlation with $D(P)$ or leaks anything at all!

### Survival Criteria
- **Survives to Lean (`PadicTwoClockFloor.lean`!)** if:
  1. Smart's $\mathbb{Z}/p^2\mathbb{Z}$ lift recovers **100%** of keys on all anomalous controls ($n = p$),
  2. $\tilde{E}(\mathbb{Z}/p^2\mathbb{Z})$ splits cleanly for every $n \ne p$ curve, AND
  3. The naive Hensel-lift formal log $\psi_{\text{log}}(n \cdot \tilde{P})$ shows zero algebraic correlation with $D(P)$ — confirming that the Two-Clock obstruction is a **100% crisp, provable $\text{Ext}^1(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/p\mathbb{Z}) = 0$ splitting theorem** we can formalize symbolically in Lean!
