# Sketch 06 — The Shadow Dimension Law *(Extended Formulations, Nonnegative vs. PSD Rank & Polytope Shadows)*

- **Status:** `SKETCHED` (Born from Paul's *"moving 3D object casting 2D shadows / quantum cancelling contradictions"* intuition; Eraser Test candidate for local Rust on `secp6k1`–`secp10k1` + **Google Colab GPU** scale-up on `secp12k1`–`secp16k1`!)
- **Target Barrier:** Unconditional exponential lower bounds on **linear / convex / LP / SDP / Cutting-Planes relaxations** of `secp256k1` inversion — and probing the exact boundary between **classical nonnegative shadows (LP)**, **quantum interference shadows (PSD)**, and **general Boolean circuits**.
- **Grand-Sketch Anchors:**
  - **Yannakakis (1991), Fiorini–Massar–Pokutta–Tiwary–de Wolf (2012), Rothvoß (2014):** Unconditional exponential lower bounds on **extension complexity** (the minimum dimension of a simple high-dimensional polytope whose 2D/low-dimensional **shadow** equals a target polytope) via **nonnegative matrix rank**!
  - **Lee–Raghavendra–Steurer (2015):** Quantum / semidefinite shadows via **Positive Semidefinite (PSD) rank** — where negative amplitudes cancel contradictions before measurement!
  - **Our Existing `RhoFloor` Bridges:** [`CuttingPlanesFloor.lean`](../RhoFloor/CuttingPlanesFloor.lean), [`ForsterSignRankFloor.lean`](../RhoFloor/ForsterSignRankFloor.lean), [`CommunicationFloor.lean`](../RhoFloor/CommunicationFloor.lean), and [`SecpHNPLattice.lean`](../RhoFloor/SecpHNPLattice.lean) (where biased-nonce signatures literally cast sequential hyperplane shadows that triangulate the secret key!).

---

## 1. Intuition (Shadows of a Higher-Dimensional Object)

Suppose an unknown 3D shape casts a single 2D shadow on a wall. From one static shadow, many different 3D shapes fit. As the object rotates (or as you collect multiple projections — just like ECDSA nonce leakage / HNP shadows!), the intersection of those shadows pins down the true higher-dimensional geometry.

Now flip the question around — this is **Yannakakis's Extension Complexity Theorem**:
> Given a complicated target shape $\mathcal{P} \subset \mathbb{R}^d$ (for instance, the **elliptic-curve graph polytope**
> $$\mathcal{P}_{E_p} := \operatorname{conv}\big\{\big(\text{bits}(k),\; \text{bits}(x(k \cdot G))\big) \in \{0,1\}^{2b} : 1 \le k < n\big\}$$
> or the **curve-membership polytope** $\mathcal{P}_{\text{curve}} := \operatorname{conv}\{\text{bits}(x) : \exists y,\, y^2 \equiv x^3 + 7 \pmod p\}$),
> **what is the smallest ambient dimension $r$ of a simple polytope $Q$ (an $r$-facet polytope, i.e. an LP of size $r$) whose linear shadow $\pi(Q)$ equals $\mathcal{P}_{E_p}$?**

- **Why "Shadow Dimension" jumps directly past local gate elimination:**
  - By Yannakakis's Theorem, the minimum classical shadow dimension $\operatorname{xc}(\mathcal{P})$ equals the **nonnegative rank** $\operatorname{rank}_+(S_{\mathcal{P}})$ of the polytope's **slack matrix** $S_{\mathcal{P}}$ (how far each vertex sits from each facet!).
  - Notice that **nonnegative rank** is strictly stronger than ordinary linear rank ($\operatorname{rank}_{\mathbb{R}} \le \operatorname{rank}_+$) because **no cancellation is allowed** — you can only add positive pieces of probability/mass!
  - By contrast, **quantum / interference shadows** allow **amplitudes with phases** (negative terms cancelling out contradictory paths before observation!), corresponding to **PSD rank** $\operatorname{rank}_{\text{psd}}(S_{\mathcal{P}})$, which can be *exponentially smaller* than $\operatorname{rank}_+$ — mirroring how Shor's algorithm collapses ECDLP via constructive/destructive interference!

---

## 2. Conjectured Law (Pencil Statement)

Consider a toy `secp`-family curve $E_p : y^2 = x^3 + 7 \pmod p$ (`secp6k1`, `secp8k1`, ..., `secp16k1`, `secp256k1`, `secp384k1`) and the **Curve-Graph Slack / Point-Distance Matrix** and **Chord-Incidence Slack Matrix**:
1. **The Elliptic-Curve Graph Polytope $\mathcal{P}_{E_p}$:** Every linear program (or nonnegative shadow / monotone/convex relaxation) separating valid `(k, x(k·G))` pairs from invalid pairs requires shadow dimension $\ge \operatorname{rank}_+(S)$.
2. **Conjecture 6A (Exponential Classical Shadow Dimension for `secp`):**
   Even though $\operatorname{rank}_{\mathbb{R}}$ of the `secp` slack matrix can be bounded by $O(b)$ on simple facets, the **fooling-set / rectangle-covering / nonnegative rank** $\operatorname{rank}_+$ of the **curve-graph** and **ECDLP decision** slack matrices grows **exponentially in $b$** ($\operatorname{rank}_+ = 2^{\Omega(b)}$), proving an unconditional **exponential lower bound on ALL linear-programming (LP) extended formulations** of `secp256k1` / `secp384k1` (and comparing `secp256k1` vs `secp384k1` directly by shadow-dimension exponent!).
3. **Conjecture 6B (Classical vs. Quantum Shadow Gap — $\operatorname{rank}_+$ vs. $\operatorname{rank}_{\text{psd}}$ vs. Sign-Rank):**
   Connect our already-verified **Forster Sign-Rank** ([`ForsterSignRankFloor.lean`](../RhoFloor/ForsterSignRankFloor.lean), which ALREADY proves $2^{126}$ sign-rank on inner-product-type curve predicates!) directly to **PSD rank** and **nonnegative rank**:
   - Does the **Frobenius / nuclear-norm / rectangle-corruption bound** (Razborov / Lee–Shraibman / Braun–Fiorini–Pokutta–Steurer) immediately give a **machine-checked $2^{\Omega(b)}$ LP extension complexity lower bound** on `secp256k1` and `secp384k1`?
   - And on toy curves (`secp6k1`–`secp12k1`), is there a measurable **gap between $\operatorname{rank}_+$ (classical shadow) and $\operatorname{rank}_{\text{psd}}$ (quantum interference shadow)** — and does **anomalous $n = p$** or **NIST `r1` vs Koblitz `k1`** behave differently under shadow rank?!

---

## 3. Compass Test (Anti-Natural-Proofs Check)

- **For LP / SDP Extended Formulations (Conjecture 6A):** **SAFE FROM RAZBOROV–RUDICH!** Nonnegative rank and PSD rank lower bounds are **already proven** to break exponential barriers (Fiorini et al. 2012, Rothvoß 2014, Lee–Raghavendra–Steurer 2015) — because LP/SDP relaxations cannot compute arbitrary PRFs!
- **For General Boolean Circuits:** Remember our honesty rule: an exponential $\operatorname{rank}_+$ lower bound does **not** automatically imply `P ≠ NP` (because non-monotone Boolean circuits *can* cancel values via NOT/XOR gates!). However, **quantifying the exact jump from $\operatorname{rank}_{\mathbb{R}} \to \operatorname{rank}_{\text{psd}} \to \operatorname{rank}_+ \to \text{sign-rank}$** maps the *exact* boundary where classical cancellation vs. quantum interference breaks the shadow wall!

---

## 4. Eraser Test & Colab Scale-Up Plan

1. **Toy-Curve Ladder (`secp6k1`, `secp8k1`, `secp10k1` locally in Rust):**
   - Compute exact **fooling-set lower bounds**, **rectangle-covering / hypergraph corruption bounds**, and **nuclear-norm / spectral-norm PSD-rank lower bounds** on the curve-graph indicator matrix $M[k, x] = \mathbf{1}[x(k \cdot G) = x]$ and the curve-membership/inner-product matrices across:
     - `secp`-shaped Koblitz curves ($y^2 = x^3 + 7$, prime $n$),
     - random-parameter `r1`-shaped curves ($y^2 = x^3 - 3x + b$, prime $n$),
     - anomalous curves ($n = p$), and
     - smooth-order curves.
2. **Prime Candidate for Google Colab GPU (`secp12k1`–`secp16k1`!):**
   - Estimating **approximate nonnegative matrix factorization (NMF)** and **PSD-rank gradient optimization** on $2^{12} \times 2^{12}$ up to $2^{16} \times 2^{16}$ curve matrices is **textbook GPU tensor algebra** — an ideal first ephemeral **Google Colab** experiment once we verify the exact small-scale signal locally!
