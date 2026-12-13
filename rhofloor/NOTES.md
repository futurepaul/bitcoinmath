# Cross-Field Complexity Field Log (`rhofloor`)

> **Purpose:** Map the sharpest 2022–2026 breakthroughs, barriers, and cross-field tunnels around proving classical circuit lower bounds for Bitcoin's `secp256k1` elliptic-curve discrete log (ECDLP) — paired with plain-English analogies so mathematical intuition stays front and center, and concrete Lean 4 stepping stones grounded in `RhoFloor`'s actual modules (`Cslib` + `VCVio`).
>
> **Honest Compass:** As charted in [`MAP.md`](file:///home/futurepaul/.t3/projects/rhofloor/MAP.md), we have already machine-checked **two outer walls** with 0 `sorry`:
> - **Blindfolded attacker wall (`RhoFloor/GenericFloor.lean`):** Any generic algorithm needs $> 2^{127}$ group operations to break `secp256k1` with probability $\ge 1/2$.
> - **First raw-circuit wall (`RhoFloor/CircuitEdge.lean`):** Any unrestricted De Morgan Boolean circuit needs $\ge 255$ input bits (for prob $\ge 1/2$) and $\ge 256$ gates + depth $\ge 1$ (exact).
>
> Between `256` gates and `2^85` (fixed-curve non-uniform) or `2^128` (curve-as-input) lies the blank center. This log surveys six active research fronts to see **which edges we can actually nibble away in Lean 4 right now**, **where every approach hits a proven brick wall**, and **where surprising cross-field shortcuts are opening up**.

---

## Executive Picture: The Locksmith & the Vault

Think of proving Bitcoin's `secp256k1` safe as proving **no locksmith on Earth can pick a specific vault door in under a billion years**:

- **`GenericFloor.lean`** proved that a *blindfolded* locksmith (who can only turn the dial via our oracle and never inspect the brass metal) needs $> 2^{127}$ turns.
- **`CircuitEdge.lean`** proved that even a locksmith with *X-ray vision* (an unrestricted Boolean circuit looking at all 513 raw bits of $(x, y)$) must still touch at least 255 pins and use at least 256 tools.
- **Why the middle is hard (The Three Walls):** Any naive proof that says *"real random locks look messy, and small toolkits can't look messy"* backfires — because a quick way to spot "messy vs. simple" can itself be turned into a lock-pick (Razborov–Rudich's **Natural Proofs** barrier).

Here is how the six frontiers below attack that gap:

| Front | Plain-English Strategy | Best Known Result (Proved) | Wall It Hits for `secp256k1` | Best Next Lean 4 Edge |
| :--- | :--- | :--- | :--- | :--- |
| **1. Meta-Complexity** | Prove *zipping files* is hard instead of staring at the lock | OWF exists $\iff$ avg-case $K^t$ / $pKt$ hard | Proves *some* OWF exists, not *specifically* `secp256k1` | Formalize Razborov–Rudich & Naor–Reingold $\mathsf{TC}^0$ barrier |
| **2. Williams / Range Avoidance** | Build a *faster map-reader* to prove small maps miss cities | $\mathsf{AM}_{\mathsf{EXP}}/2^{n^\varepsilon} \not\subseteq \text{SIZE}(2^n/n)$ (STOC 2025) | Naturally separates huge classes ($\mathsf{NEXP}$, $\mathsf{E}^{\mathsf{NP}}$), not $\mathsf{NP}\cap\mathsf{coNP}$ | Formalize $\mathsf{Avoid}$ + `AsymptoticExpECDLP → NP ⊄ P/poly` |
| **3. Algebraic Circuits & GCT** | Force the locksmith to use clean arithmetic ($+,\times$), not arbitrary Lego | Super-poly bounds for constant-depth arithmetic over *any* field $\mathbb{F}_p$ (2024) | Constant-depth arithmetic $\ll$ general Boolean circuits; GCT occurrence obstructions dead | **Lange–Winterhof polynomial degree lower bound for `secp256k1`** |
| **4. Gate Elimination** | Yank Jenga pins out of the circuit one input bit at a time | $3.1n$ ($B_2$, 2022) and $5n$ ($U_2$/De Morgan, 2002) | Local "troubled-gate" knots stall Jenga at linear size (~1,280 gates for $n=256$) | **Push `CircuitEdge.lean` from `256` to `> 512` via De Morgan rewriting** |
| **5. AI-GGM & AGM** | Give the blindfolded burglar a cheat sheet, OR remove the blindfold if they show their algebra | $ST^2 = \tilde{\Omega}(\epsilon N)$ (AI-GGM); AGM $\to$ GGM transfer conditions (2024) | Still assumes group-respecting or algebraic behavior (not arbitrary bit-twiddling) | **Formalize AI-GGM ($ST^2 = \tilde{\Omega}(N)$) + $O(n^{1/3})$ Bernstein–Lange circuit** |
| **6. Swarms & Cross-Field** | Lean 4 agent desks + tunnels from Data Structures, TFNP, & Additive Combinatorics | PFR in Lean 4 (3 wks); TFNP/lifting separations (2024); $\mathsf{NC}^0\text{-Avoid} \leftrightarrow$ data structures (2025) | Swarms verify edges fast, won't invent new math on autopilot; data-structure bounds also open | **Barrier Desk + `AC⁰` lower bound + Hasse ($h=1$) + PFR-style Blueprint** |

---

## 1. Meta-Complexity & Time-Bounded Kolmogorov Complexity ($K^t$, MCSP, $pKt$)

### Plain-English Analogy: *The Un-Zippable Fingerprint*
Suppose you want to prove a safe cannot be cracked. Traditional complexity proofs try to invent a **fast visual test** that separates "truly random safes" from "cheap toy safes" — but Razborov and Rudich showed a cruel paradox: if your visual test is fast and works on most safes, a burglar can use *your own test* to crack cryptographic disguises!

Meta-complexity sidesteps that paradox by changing the question. Instead of staring at a specific safe, ask a self-referential question about **compression**:
> *"Given a long string of bits, how hard is it to tell whether there exists a tiny, fast program (a quick `.zip` extractor) that outputs it?"*

Think of a cryptographic function like a blender: it's easy to turn a short recipe (private key) into a smoothie (public key), so the smoothie is secretly "fast-zippable." A random smoothie is *not* fast-zippable. If you can always tell fast-zippable strings from random ones, you can spot the hidden recipe and break cryptography; conversely, **if telling fast-zippable from random is hard, then unbreakable locks automatically exist!**

### What Actually Happened (2020–2026 Literature)
This has been the single hottest paradigm shift in theoretical cryptography over the past six years:
- **Liu & Pass (FOCS 2020, *"On One-Way Functions and Kolmogorov Complexity"*; CACM 2023):** Proved a landmark exact equivalence: **one-way functions (OWFs) exist if and only if time-bounded Kolmogorov complexity ($K^t$) is mildly hard on average.** For the first time, the foundation of all symmetric cryptography was proved equivalent to a single, natural, parameter-free complexity problem.
- **Ilango, Ren, & Santhanam (STOC 2022):** Showed deep robustness of average-case meta-complexity via pseudorandomness, mapping how MCSP (Minimum Circuit Size Problem) and MKtP behave across input distributions.
- **Hirahara (CCC 2022, *"Symmetry of Information from Meta-Complexity"*; FOCS 2022):** Pioneered *non-black-box* worst-case-to-average-case reductions for meta-complexity — showing how failures of classical information-theoretic laws (like "symmetry of information") in the time-bounded world link worst-case complexity directly to average-case hardness, **bypassing classical black-box / relativizing barriers**.
- **Liu & Pass (2023):** Extended the characterization toward *NP-hardness* of distributional time-bounded Kolmogorov complexity (and proposed the Meta-Complexity Padding Conjecture linking worst-case approximate MCSP directly to OWFs).
- **Hirahara, Lu, & Oliveira (TCC 2024, *"One-Way Functions and $pKt$ Complexity"*):** Introduced **$pKt$ complexity** (a probabilistic variant of Levin's $Kt$) to close the gap between one-sided and two-sided error average-case algorithms, showing OWFs follow from standard worst-case assumptions ($\mathsf{BPEXP} \not\subseteq \mathsf{P}/\text{poly}$) *if* worst-case failure of symmetry of information for $pKt$ lifts to average-case failure.
- **Liu & Pass (2025, *"Hardness Along the Boundary"*):** Pushed further toward *pure worst-case* characterizations, studying whether worst-case hardness at the sharp boundary between $Kt$-random and "near-$Kt$-random" strings characterizes OWFs under plausible derandomization hypotheses.

**What is proved vs. open:**
- **Proved:** Average-case hardness of $K^t$ / $pKt$ $\iff$ existence of One-Way Functions.
- **Still Open:** An unconditional proof that *pure worst-case* $\mathsf{NP}$-hardness (or $\mathsf{P} \neq \mathsf{NP}$) alone implies OWFs (ruling out Impagliazzo's "Pessiland"), and any unconditional proof that $K^t$ is hard!

### How It Shrinks the `secp256k1` Haystack (and Which Wall It Hits)
- **Why it matters for `rhofloor`:**
  1. It explains *why* Razborov–Rudich Natural Proofs is **specifically lethal for Discrete Log**: **Naor & Reingold (1997)** built pseudorandom functions inside $\mathsf{TC}^0$ (tiny constant-depth threshold circuits) assuming DDH/DLog is hard, and Avi Wigderson observed in Razborov–Rudich (1997) that *unconditionally*, no natural proof can prove exponential lower bounds for DLog (if DLog is hard, the proof breaks its own PRF; if DLog is easy, the bound is false!).
  2. Meta-complexity shows **how to dodge Natural Proofs**: by using *non-black-box, self-referential* invariants (like how well a circuit compresses its own inputs/outputs, or whether a circuit breaks symmetry of information) rather than generic "looks random" truth-table tests.
- **The Wall It Hits:** Meta-complexity gives **existential** cryptography (*some* universal OWF built from $K^t$ is hard), **not** hardness of a *specific* algebraic curve like `secp256k1`! Even if someone proved $K^t$ is hard tomorrow, `secp256k1` could still have a secret algebraic backdoor (just like anomalous curves or smooth-order curves do) unless we also connect elliptic-curve scalar multiplication to $K^t$ / pseudorandomness.

### Candidate Lean 4 Stepping Stones (Provable Today)
1. **Formalize the Natural Proofs Barrier (`RhoFloor/Barriers/NaturalProofs.lean`):** Define `IsNaturalProperty` (constructivity + largeness) over `BoolCircuit` in `Cslib` and prove Razborov–Rudich's core implication: if a natural property separates a circuit class $\mathcal{C}$ from a PRF computable in $\mathcal{C}$, then it distinguishes that PRF from random. (This becomes the first tile of our "Barrier Desk" so future proof attempts don't walk into a proven dead end.)
2. **Formalize DLog Self-Randomizability (Worst-Case $\to$ Average-Case on `secp256k1`):** Prove in `RhoFloor/CircuitEdge.lean` that **random self-reducibility** holds for `secp256k1`: given *any* circuit `C : BoolCircuit 513 256` with `SolvesSecpWithProb C 1 2` (or even `1 / poly`), adding a random shift $r \cdot G$ yields a randomized solver succeeding on *every* scalar $x \in \mathbb{Z}/n\mathbb{Z}$ with high probability. (Connects worst-case exact hardness `SolvesSecpExact` directly to average-case `SolvesSecpWithProb`!)
3. **Hard-Core Predicate Lemma (Goldreich–Levin on `Secp256k1.Subgroup`):** Prove that if scalar multiplication $x \mapsto x \cdot G$ is a one-way permutation (on `GoodCurve`), then inner-product parity $\langle x, r \rangle \bmod 2$ is pseudorandom — directly linking `AsymptoticExpECDLP` to OWF/PRG existence in `VCVio`.

---

## 2. Williams' Algorithmic Method & Range Avoidance (`Avoid`)

### Plain-English Analogy: *Proving a Pocket Atlas Is Incomplete by Reading It Fast*
Imagine someone hands you a thin pocket atlas (a small circuit) and claims it maps every single house in the entire galaxy. How do you prove them wrong?
- **The Old Way (hits Natural Proofs):** Pick a random house and argue it's "too weird" for any pocket atlas.
- **Ryan Williams' Judo Flip:** Instead of attacking the atlas, **build a slightly-faster-than-brute-force index reader** that scans *any* pocket atlas and tells you whether it contains at least one valid route (a faster SAT / circuit-acceptance algorithm). By a clever diagonalization trick (essentially asking the atlas to disagree with the fast reader), **a faster algorithm to analyze small circuits automatically proves that small circuits CANNOT compute hard functions!**

**Range Avoidance (`Avoid`)** makes this even more concrete: imagine a printing press that takes a 100-bit seed and prints a 200-bit barcode. Because there are way more 200-bit barcodes than 100-bit seeds, *most* barcodes can never be printed. Your job is embarrassingly easy to state: **look at the blueprints of the printing press (the circuit) and output ONE 200-bit barcode it can never print.** Finding a "missed string" sounds trivial — yet Oliver Korten proved that doing it efficiently is *equivalent* to proving exponential circuit lower bounds!

### What Actually Happened (2021–2026 Literature)
- **Foundations — Ryan Williams (2011/2014) & Murray–Williams (STOC 2018):** Proved $\mathsf{NEXP} \not\subseteq \mathsf{ACC}^0$ and $\mathsf{NQP} \not\subseteq \mathsf{ACC}^0$ by designing slightly faster SAT algorithms for $\mathsf{ACC}^0$ circuits. Crucially, this proof is **non-natural** (it uses diagonalization + easy-witness simulation, so it does not give a "large" property distinguishing random functions).
- **Oliver Korten (FOCS 2021):** Formulated **Range Avoidance (`Avoid`)** as a complete problem for $\mathsf{APEPP}$ and (building on Jeřábek's bounded arithmetic) proved that an $\mathsf{FP}^{\mathsf{NP}}$ algorithm for `Avoid` is **equivalent** to exponential circuit lower bounds for $\mathsf{E}^{\mathsf{NP}}$ (and gives explicit constructions of Ramsey graphs, rigid matrices, and hard truth tables).
- **Ren, Santhanam, & Wang (FOCS 2022, *"On the Range Avoidance Problem for Circuits"*):** Unified Williams' algorithmic method and Korten's range avoidance into one clean framework, showing how circuit-analysis algorithms yield range-avoidance algorithms and vice versa.
- **Chen, Huang, Li, & Ren (STOC 2023):** Invented "satisfying-pairs" algorithms for range avoidance / remote point problems to prove **near-maximum** circuit lower bounds for exponential classes like $\mathsf{S}_2\mathsf{E}$ and $\Sigma_2\mathsf{E}$.
- **Ilango, Li, & Williams (STOC 2023, *"Indistinguishability Obfuscation, Range Avoidance, and Bounded Arithmetic"*):** Showed the flip side: assuming strong cryptography (iO / witness encryption), deterministic range avoidance is *hard*.
- **Yilei Chen & Jiatu Li (STOC 2024):** Extended cryptographic hardness of range avoidance down to **very weak (constant-depth) circuits** using witness encryption.
- **Korten & Pitassi (FOCS 2024, *"Strong vs. Weak Range Avoidance and the Linear Ordering Principle"*):** Mapped the proof-theoretic backbone of strong vs. weak range avoidance in bounded arithmetic.
- **Korten, Pitassi, & Impagliazzo (2025):** Connected **$\mathsf{NC}^0$ Range Avoidance** (circuits where each output bit only reads a constant number of input bits!) directly to **static data structure lower bounds in the cell-probe model** and refuting pseudorandom CSPs!
- **Lijie Chen, Jiatu Li, & Jingxun Liang (STOC 2025, *"Maximum Circuit Lower Bounds for Exponential-Time Arthur Merlin"*):** Using an iterative win-win paradigm and uniform hardness-vs-randomness, proved that $\mathsf{AM}_{\mathsf{EXP}} / 2^{n^\varepsilon}$ requires **near-maximum $2^n/n$ circuits** — pushing the algorithmic method to its sharpest quantitative ceiling yet.

### How It Shrinks the `secp256k1` Haystack (and Which Wall It Hits)
- **What it unlocks:** It proves **Natural Proofs is NOT the end of the road!** Non-natural lower bounds *do* exist and have been pushed all the way to near-maximum $2^n/n$ size (STOC 2025) — just for *high* complexity classes.
- **The Double Wall for `secp256k1`:**
  1. **The Class-Height Wall:** Williams' method and Range Avoidance naturally produce lower bounds for *massive* classes ($\mathsf{NEXP}$, $\mathsf{E}^{\mathsf{NP}}$, $\mathsf{S}_2\mathsf{E}$, $\mathsf{AM}_{\mathsf{EXP}}$) via diagonalization. Bitcoin's ECDLP sits all the way down in **$\mathsf{NP} \cap \mathsf{coNP}$** (in fact, $\mathsf{TFNP}$-adjacent / promise-$\mathsf{UP}$, since every curve point $Q \in \langle G \rangle$ has a *unique* discrete log $x$ verifiable in polynomial time!). Diagonalization cannot directly target a specific low-complexity algebraic function like ECDLP.
  2. **The Algebraic Inversion Twist:** What happens if you try to apply the algorithmic method *in reverse* to `secp256k1`? Notice that the forward map $f(x) = x \cdot G$ is a **small circuit** (`Poly(ℓ)` size), and checking whether a point $Q = (X, Y)$ is *not* in the range of a small ECDLP-approximating circuit is a range-avoidance instance! Worse yet, if `secp256k1` *is* cryptographically hard, then by Ilango–Li–Williams (2023) and Chen–Li (2024), **Range Avoidance for circuits computing cryptographic maps must be hard** — meaning you can't expect a generic fast SAT/Avoid solver to work on circuits big enough to compute elliptic-curve arithmetic (which lies in $\mathsf{NC}^2$ / $\mathsf{P}$, well above $\mathsf{AC}^0$).
  3. **The One Live Opening:** Using Williams-style algorithms to prove lower bounds against **weak circuit classes** (like $\mathsf{ACC}^0$, $\mathsf{AC}^0[m]$, or depth-2 threshold circuits) for *algebraic* problems where SAT/CAPP *does* have sub-exponential algorithms — though even there, pushing the target function down from $\mathsf{NQP}$ to ECDLP requires replacing diagonalization with a direct algebraic invariant.

### Candidate Lean 4 Stepping Stones (Provable Today)
1. **Complexity Bridge (`RhoFloor/ComplexityBridge.lean`):** Prove `AsymptoticExpECDLP kMin → (∃ L ∈ NP, L ∉ P/poly)` (and thus `→ P ≠ NP`), using the polynomial-time verifier `jacSMul` we already wrote in `Secp256k1.lean`! This is already on `MAP.md`'s near-term list and formally anchors `rhofloor` to `Cslib` / `pequalnp-proofs`.
2. **Formalize Range Avoidance (`Avoid`) over `Cslib.Circuits`:** Define `RangeAvoidance (C : BoolCircuit m k)` (for $m < k$) as finding $y \in \{0,1\}^k \setminus \operatorname{Im}(C)$, prove totality via pigeonhole (`Fintype.card`), and formalize the elementary direction: *if $C$ is a truth-table generator of small circuits, any solution to `Avoid(C)` is a Boolean function with circuit lower bound $> s$*. (A clean ~150-line Lean 4 jewel!)
3. **Formalize Relativization (Baker–Gill–Solovay) Toy Witness:** In our Barrier Desk, show that relative to a DLog oracle, `secp256k1`-style ECDLP is solvable in 1 query — formally documenting why pure black-box diagonalization cannot prove `AsymptoticExpECDLP`.

---

## 3. Algebraic Circuit Lower Bounds, GCT & Elliptic-Curve Polynomials

### Plain-English Analogy: *Carving a Twisted Pretzel Using Only Straight Plywood Cuts*
A general Boolean circuit is a chaotic pile of tiny Lego bricks: you can take the 17th bit of an $x$-coordinate, XOR it with the 204th bit of a $y$-coordinate, and scramble everything into unrecognizable mush. That's why Boolean lower bounds stall around $3.1n$.

**Algebraic circuits** change the rules: instead of bit-shredding Lego bricks, the attacker must work **natively inside Bitcoin's prime field $\mathbb{F}_p$**, using only addition ($+$) and multiplication ($\times$) gates to build a polynomial $P(X, Y)$. Imagine trying to sculpt a wildly twisted 3D pretzel (the discrete log map $x \cdot G \mapsto x$) using only a handful of straight plywood cuts stacked only a few layers deep (constant-depth arithmetic circuits).

Elliptic curves *already speak polynomial*:
- **Division polynomials $\psi_m(x)$** encode scalar multiplication $m \cdot P$ as rational functions of degree $\sim m^2$.
- **Semaev summation polynomials $S_r(x_1, \dots, x_r)$** encode "$P_1 + \dots + P_r = \mathcal{O}$" as multivariate polynomials.
So attacking ECDLP in **algebraic** models first is like testing whether any clean polynomial shortcut exists before tackling bit-twiddling Boolean chaos!

### What Actually Happened (2021–2026 Literature)
This field has seen **genuine unconditional breakthroughs** over the past five years — and one decisive barrier:
- **Limaye, Srinivasan, & Tavenas (FOCS 2021, *"Superpolynomial Lower Bounds Against Low-Depth Algebraic Circuits"*):** Proved the **first-ever superpolynomial lower bounds** for constant-depth algebraic circuits (e.g., against Iterated Matrix Multiplication $\text{IMM}_{n,d}$), using set-multilinearization and partial-derivative rank measures. *Catch:* Their proof originally required characteristic $0$ (or large characteristic).
- **Amireddy, Garg, Kayal, Saha, & Thankey (2022 / ICALP 2023, *"Low-depth arithmetic circuit lower bounds via shifted partials"*):** Proved low-depth arithmetic circuit lower bounds directly via **shifted partial derivatives**, bypassing set-multilinearization and random restrictions.
- **Michael A. Forbes (CCC 2024, *"Low-Depth Algebraic Circuit Lower Bounds over Any Field"*):** **Broke the characteristic barrier!** Using the *Binet–Minc identity* (plus a logical transfer principle), Forbes extended LST's constant-depth algebraic circuit lower bounds to **every finite field $\mathbb{F}_p$**, including prime fields of arbitrary characteristic!
- **Robert Andrews & Avi Wigderson (FOCS 2024, *"Constant-Depth Arithmetic Circuits for Linear Algebra Problems"*):** A crucial *upper-bound* surprise! They proved that polynomial GCD, discriminants, resultants, and Bézout coefficients *do* have polynomial-size **constant-depth** arithmetic formulas — warning lower-bound hunters which algebraic primitives are actually *easy* in shallow depth!
- **Hakoniemi, Limaye, & Tzameret (2024–2025) & Behera, Limaye, Ramanathan, & Srinivasan (2025):** Pushed the LST + Forbes finite-field machinery into **propositional proof complexity**, proving lower bounds for constant-depth fragments of the **Ideal Proof System (IPS)** over fixed finite fields $\mathbb{F}_p$.
- **The Two Algebraic Barriers (Honest Check):**
  1. **Algebraic Natural Proofs (Forbes–Shpilka–Volk, STOC 2017 / ToC 2018):** Formalized the algebraic analogue of Razborov–Rudich. Standard rank/partial-derivative methods are "algebraically natural" and are blocked from proving *general* (unbounded-depth) algebraic circuit lower bounds if succinct hitting sets for Polynomial Identity Testing (PIT) exist.
  2. **Geometric Complexity Theory (GCT) Status (Bürgisser–Ikenmeyer–Panova, JAMS; Dörfler–Ikenmeyer–Panova; Bläser–Ikenmeyer 2025 survey):** Mulmuley–Sohoni's original GCT dream of separating $\mathsf{VP}$ vs. $\mathsf{VNP}$ via **occurrence obstructions** (finding a symmetry representation present in Permanent and completely absent in Determinant) is **provably dead** (BIP proved occurrence obstructions do not exist). **Multiplicity obstructions** remain open in principle, but require controlling notoriously intractable Kronecker and plethysm coefficients.
- **Elliptic-Curve Polynomial Lower Bounds (Already Unconditional!):**
  - **Coppersmith & Shparlinski (J. Cryptology 2000)** and **Tanja Lange & Arne Winterhof (COCOON 2002, *"Polynomial Interpolation of the Elliptic Curve and XTR Discrete Logarithm"*; AAECC 2003, *"Interpolation of the Elliptic Curve Diffie-Hellman Mapping"*)** proved **unconditional exponential lower bounds on the degree** of any polynomial $f(X) \in \mathbb{F}_p[X]$ (or bivariate $f(X,Y)$) that interpolates the ECDLP map $x \cdot G \mapsto x$ on a large subset of points — using nothing more than elementary group-law / root-counting arguments and Weil/Hasse character-sum bounds! (Over a subset of size $M$ on an order-$n$ curve, the interpolating degree must be huge — near $\Omega(n)$ for exact interpolation, and exponentially large even for partial interpolation.)

### How It Shrinks the `secp256k1` Haystack (and Which Wall It Hits)
- **What we CAN attack in algebraic models right now:**
  1. **Exact & Partial Polynomial Degree of `secp256k1` ECDLP:** Unlike general Boolean circuits, proving that *no low-degree polynomial over $\mathbb{F}_p$* can compute `secp256k1` ECDLP (or even agree with it on half the curve!) is **completely unconditional and 100% provable** via Lange–Winterhof!
  2. **Constant-Depth Arithmetic Circuits over $\mathbb{F}_p$:** Thanks to Forbes (CCC 2024), LST-style lower bounds now work over finite fields $\mathbb{F}_p$! Could we prove that **no polynomial-size constant-depth arithmetic circuit over $\mathbb{F}_p$** computes the `secp256k1` ECDLP interpolation polynomial? **YES, in fact even simpler:** a constant-depth arithmetic circuit of size $s$ and syntactic degree $d$ computes a polynomial of degree $\le d$, whereas Lange–Winterhof shows the ECDLP polynomial over $\mathbb{F}_p$ has **degree $\Omega(n) \approx 2^{256}$**! (Wait: be honest about the catch! Over $\mathbb{F}_p$, an arithmetic circuit of *linear* depth $O(\log p)$ CAN compute degree $p-1$ polynomials via repeated squaring $X \mapsto X^2 \mapsto \dots \mapsto X^{p-1}$! So degree alone only kills **bounded-degree** algebraic circuits, not depth-$256$ repeated-squaring circuits. Even worse, **Semaev summation polynomials** $S_r$ have degree $2^{r-2}$ in each variable and small circuits for small $r$, so attacks via Semaev polynomials run into Gröbner-basis degree-of-regularity walls rather than evaluation-circuit walls.)
- **The Wall It Hits:**
  1. **Repeated squaring (`depth ~ 256`):** Over $\mathbb{F}_p$, Fermat's Little Theorem $a^{p-1} \equiv 1$ means an algebraic circuit of depth $\approx 256$ can already jump to degree $p - 1$. That's why *degree* lower bounds only beat shallow/low-degree arithmetic circuits, not general arithmetic circuits of depth $\log p$.
  2. **Boolean $\neq$ Arithmetic:** Even a full $\mathsf{VP} \neq \mathsf{VNP}$ proof wouldn't automatically stop a Boolean circuit that chops $X \in \mathbb{F}_p$ into individual bits (bit-extraction is non-algebraic, though over $\mathbb{F}_p$ it *is* representable as a degree-$p$ polynomial!).

### Candidate Lean 4 Stepping Stones (Provable Today)
1. **Unconditional Polynomial Interpolation Degree Lower Bound for `secp256k1` (`RhoFloor/AlgebraicFloor.lean`) — *HIGH-SIGNAL QUICK WIN*:**
   - **Exact version (zero heavy machinery!):** Prove that any polynomial $P(X, Y) \in \mathbb{F}_p[X, Y]$ (reduced modulo $Y^2 - X^3 - 7$) that agrees with `secp256k1` ECDLP ($P(x_k, y_k) = k \bmod p$) on $S$ distinct points of $\langle G \rangle$ — or even just on an arithmetic progression of scalars — must have degree $\ge \Omega(\sqrt{S})$ (and for exact ECDLP on all $n-1$ affine points, degree $\ge (n-1)/3$ or similar via Bézout / root-counting on the curve $Y^2 = X^3 + 7$!).
   - *Why it's awesome:* Uses pure Mathlib `Polynomial` / `MvPolynomial` + our already-verified `Secp256k1.curve`, gives an **exponential ($\approx 2^{254}$) unconditional lower bound** against bounded-degree algebraic circuits on Bitcoin's exact curve, and directly builds toward Lange–Winterhof (2002)!
2. **Formalize `Semaev` $S_2, S_3$ and Division Polynomials $\psi_1, \dots, \psi_k$ for `y² = x³ + 7`:** Because `secp256k1` has $a_1 = a_2 = a_3 = a_4 = 0, a_6 = 7$, its division polynomials and Semaev $S_3(x_1, x_2, x_3) = (x_1 - x_2)^2 x_3^2 - 2((x_1 + x_2)(x_1 x_2) + 28) x_3 + (x_1 x_2)^2 - 28(x_1 + x_2)$ are extraordinarily clean! Proving `S_3(x(P), x(Q), x(P+Q)) = 0` connects `rhofloor` directly to the algebraic cryptanalysis literature.
3. **Algebraic Circuit Model over `ZMod p`:** Define `ArithCircuit p m` (gates `+`, `*`, constants in `ZMod p`) and prove `eval_degree_le` (a depth-$d$ fan-in-2 arithmetic circuit has formal degree $\le 2^d$), immediately combining with Stepping Stone #1 to prove: **any arithmetic circuit over $\mathbb{F}_p$ computing exact `secp256k1` ECDLP has depth $\ge 250$** (unconditionally, with 0 `sorry`!).

---

## 4. Concrete Boolean Circuit Lower Bounds & Gate Elimination

### Plain-English Analogy: *Pulling Jenga Blocks Out of a Mystery Machine One Pin at a Time*
Gate elimination is the most bare-knuckle, zero-magic proof method in all of circuit complexity. You don't need fancy algebra or cryptography. You just take *any* circuit that claims to compute your function, pick one input wire, and **clamp it to `0` or `1`** (or a simple linear equation like $x_1 = x_2 \oplus 1$).

Watch what happens when you clamp an input to `0` into an `AND` gate: that `AND` gate immediately turns into a constant `0`, which kills the gate feeding out of it too — a little chain reaction of falling dominoes!
- If *every* wire you clamp knocks down at least **3 gates**, and you can do this $n$ times before the circuit becomes trivial, then the original circuit *must* have had at least **$3n$ gates**.

**Why does Jenga stall right around `3.1n` (or `5n` in De Morgan circuits)?**
Because circuits can weave sneaky local knots called **"troubled gates"** — little triangles of wires where clamping any single input only collapses 1 or 2 gates instead of 4. Worse, after you clamp a few dozen wires, your clean starting function gets distorted into a sub-function you still have to prove is non-trivial. You're trying to prove a skyscraper is tall by pulling out one brick at a time from the ground floor — and once you clear the lobby (~3–5 gates per input bit), you lose sight of the upper floors!

### What Actually Happened (2016–2026 Literature)
A critical distinction directly affects `rhofloor`: **which gates are allowed in your basis?**
- **Full Binary Basis $B_2$** (all 16 two-input gates, including `XOR` / `XNOR` at cost 1):
  - **Blum (1984):** $3n - o(n)$ (stood for 32 years!).
  - **Find, Golovnev, Hirsch, & Kulikov (FOCS 2016; expanded journal version in *Computational Complexity* 2023):** Broke the $3n$ barrier with **$(3 + \frac{1}{86})n - o(n) \approx 3.011n$** for explicit **affine dispersers** using circuits with cycles and weighted gate elimination.
  - **Jiatu Li & Tianqi Yang (STOC 2022, *"3.1n − o(n) Circuit Lower Bounds for Explicit Functions"*):** Pushed the world record to **$3.1n - o(n)$** over $B_2$ by tracking a refined potential function for "troubled gates" (gates with awkward fan-out/parity neighborhoods) combined with affine restrictions on affine dispersers. This remains the **world record** for general explicit single-output Boolean circuits over $B_2$.
- **De Morgan Basis $U_2$ (`AND`, `OR`, `NOT` — NO primitive `XOR`, which is LITERALLY `Cslib`'s `Boolean.signature` in `rhofloor`!):**
  - **Lachish & Raz (2001):** $4.5n - o(n)$.
  - **Iwama & Morizumi (2002):** **$5n - o(n)$** for strongly-two-dependent / $(n - o(n))$-mixed functions (still the world record over $U_2$!).
  - **Amano & Tarui (2008):** Proved a matching **$5n + o(n)$ upper bound** for $(n - o(n))$-mixed functions — proving that the standard "mixedness" property literally *cannot* go past $5n$!
- **Fresh 2025–2026 Ideas Pushing Past the Bottleneck:**
  - **Kulikov, Mikhailin, Mokhov, & Podolskii (*Theory of Computing*, 2025):** Investigated circuit complexity of linear operators over semigroups, looking beyond single-output Boolean functions toward multi-output / structured algebraic operators.
  - **Marco Carmosino, Ngu Dang, & Tim Jackman (2026, *"Constructive Separations from Gate Elimination"*):** **Huge direct insight for Lean 4 formalization!** They demystified gate elimination's notorious case explosion by formalizing circuit simplification as **term graph rewriting systems** and building explicit *refuters* (algorithms that output a concrete witness input where a too-small circuit fails). Crucially, they proved that **the De Morgan basis (`AND`/`OR`/`NOT`) admits a *convergent* term-graph rewriting system**, whereas $B_2$ (with `XOR`) lacks clean convergence!

### How It Shrinks the `secp256k1` Haystack (and Which Wall It Hits)
- **Good news for `rhofloor` right now:**
  1. `RhoFloor/CircuitEdge.lean` currently proves `256 ≤ C.size` for exact `secp256k1` circuits (`BoolCircuit 513 256`) using *zero* gate elimination — just proving that all 256 output wires must be distinct gate wires (none can be a raw input wire).
  2. Because `Cslib`'s `Boolean.signature` is **De Morgan ($U_2$-style)** (where `XOR` isn't a primitive gate) AND `secp256k1` ECDLP has **256 outputs** and **513 inputs**, we have massive room to push our concrete Lean 4 lower bound far above `256` gates!
  3. Even better: Carmosino–Dang–Jackman (2026)'s convergent De Morgan rewriting framework is *tailor-made* for a clean, bug-free Lean 4 proof! And notice `CircuitEdge.lean` already uses a **constructive witness table** (`18` concrete `secp256k1` points verified by `decide`) — exactly the "refuter" philosophy!
- **The Wall It Hits:**
  - Gate elimination is inherently **linear** in input/output size! Even if we ported the full world-record $5n$ De Morgan machinery onto `secp256k1`'s 256-bit effective input/output, we would land somewhere around **1,000–2,500 gates** — still astronomically shy of $2^{85}$ or $2^{128}$.
  - Worse, classic gate elimination assumes you can freely restrict *arbitrary* subsets of input bits independently, whereas valid `secp256k1` inputs $(x, y)$ are **locked onto the curve $y^2 \equiv x^3 + 7 \pmod p$** (a sparse $2^{256}$-sized slice inside $\{0,1\}^{513}$!). Clamping raw input bits arbitrarily can knock you off the curve! So for `secp256k1`, **output-side / multi-output** gate elimination or **witness-refuter** elimination on the curve is much cleaner than blind input-variable restriction.

### Candidate Lean 4 Stepping Stones (Provable Today)
1. **Beat `256` Gates → `≥ 510` Gates & Depth `≥ 8` on `secp256k1` (`RhoFloor/CircuitEdge.lean`):**
   - **Depth `≥ 8` (super clean!):** Each fan-in-2 gate of depth $d$ can depend on at most $2^d$ input bits! We *already* proved `secp256k1_inputSupport_ge_255` for the whole circuit; if we prove that **a single output bit** (say, bit 0 — the parity of the private key $x$) must depend on at least $k$ input bits (provable via a small table of verified `secp256k1` witness pairs, or via `secp256k1` curve density!), then `depth ≥ ⌈log₂ k⌉`. In fact, even better: if bit 0 depends on $> 128$ input bits, then **depth $\ge 8$** immediately — AND the cone of bit 0 alone needs $\ge 128$ gates, which combined with 255 *other* distinct output gates gives **`C.size ≥ 255 + 128 = 383`**, or **`≥ 510` gates** if bit 0 depends on $\ge 255$ bits and we separate internal vs. output gates!
   - *Bonus:* Can we prove `SolvesSecpExact C →` bit $j$ of $x$ cannot be computed by any single De Morgan gate of 2 input bits (eliminating depth 1)? Yes — just expand our 18-point `decide` witness check to ~30 points to kill all $\binom{513}{2} \cdot 8$ depth-1 gates, giving **depth `≥ 2`** and pushing gate count cleanly past `256`!
2. **Formalize De Morgan Gate Elimination (`2n` or `3n` for `Parity` / `InnerProduct` in `Cslib`):** Build a reusable `Cslib` gate-elimination lemma inspired by Carmosino–Dang–Jackman (2026)'s convergent De Morgan simplification rules (constant propagation + single-fanout collapse). Proving `3 * n - 3 ≤ C.size` for $n$-bit `XOR` over De Morgan circuits takes ~200 lines and gives `rhofloor` a general-purpose gate-elimination engine.
3. **Rule Out $\mathsf{AC}^0$ for ECDLP (via Håstad's Switching Lemma or Sensitivity):** Prove that `secp256k1` ECDLP (or asymptotic `GoodCurve` ECDLP) has high average sensitivity / cannot be approximated by shallow constant-depth unbounded-fan-in circuits (`AC⁰`). (Wait: remember we can't cross into `TC⁰` with natural proofs because of Naor–Reingold — so `AC⁰` and `AC⁰[q]` are the exact unconditional ceiling of classical circuit-class lower bounds!)

---

## 5. Auxiliary-Input Generic Group Model (AI-GGM) & Algebraic Group Model (AGM)

### Plain-English Analogy: *The Burglar's Cheat Sheet vs. The Transparent Glass Vault*
Our already-verified `RhoFloor/GenericFloor.lean` models a **blindfolded burglar with empty pockets**: they walk into the vault knowing nothing about `secp256k1` except its size $n$, and every turn of the dial goes through our oracle ($> 2^{127}$ turns required).

That leaves **two massive blind spots** compared to real-world circuits. Two intermediate models close them one by one:
1. **AI-GGM (Auxiliary-Input Generic Group Model) — *The Cheat-Sheet Burglar*:**
   Bitcoin's curve `secp256k1` has been public since 2009! A real non-uniform Boolean circuit `BoolCircuit 513 256` can hardcode a giant precomputed table built specifically for `secp256k1`. AI-GGM lets the burglar spend *infinite* time studying the curve before the heist, write down an **$S$-bit cheat sheet**, and then enter the vault (still blindfolded) to do **$T$ online group operations**.
   - **Bernstein & Lange (2012 / ASIACRYPT 2013)** proved this *actually helps!* With an $S = n^{1/3}$ cheat sheet of "distinguished points," the burglar cuts online work from $\sqrt{n} \approx 2^{128}$ down to **$n^{1/3} \approx 2^{85.3}$**! (That's why `CircuitDefs.lean` sets `B = 2^85`, NOT `2^126`, for fixed-curve circuits!)
   - **Corrigan-Gibbs & Kogan (EUROCRYPT 2018)** proved the cheat-sheet burglar *can't do any better*: **$S \cdot T^2 = \tilde{\Omega}(\epsilon N)$**. If $S = T$, then $T^3 \gtrsim N \implies T \gtrsim N^{1/3} \approx 2^{85.3}$!
2. **AGM (Algebraic Group Model) — *The "Show Your Work" Burglar*:**
   Now **take the blindfold completely off**! The burglar can stare at the raw 513 bits of $(x, y)$ on `secp256k1`, exploit GLV endomorphisms, inspect bit patterns — *except* for one rule: whenever they output a group element $Z$, they must also hand over an algebraic "receipt" $(a_1, \dots, a_k)$ proving $Z = a_1 P_1 + \dots + a_k P_k$ from points they already saw.

### What Actually Happened (2018–2026 Literature)
- **Bernstein & Lange (2012 / ASIACRYPT 2013, *"Non-uniform cracks in the concrete: the power of free precomputation"*):** Demonstrated the concrete $O(N^{1/3})$ non-uniform preprocessing attack on fixed elliptic curves, showing why single-curve non-uniform security is strictly weaker than uniform security.
- **Corrigan-Gibbs & Kogan (EUROCRYPT 2018, *"The Discrete-Logarithm Problem with Preprocessing"*):** Formalized AI-GGM and proved the **tight** bound $ST^2 = \tilde{\Omega}(\epsilon N)$ for discrete log with $S$-bit preprocessing advice and $T$ online queries (using presampling / bit-fixing reductions).
- **Coretti, Dodis, & Guo (CRYPTO 2018):** Unified non-uniform / auxiliary-input security across ideal models (Random Oracle, Ideal Cipher, and AI-GGM) via the **bit-fixing / presampling technique** (which is dramatically simpler to formalize than compression arguments!).
- **Akshima, Cash, Drucker, & Wee (CRYPTO 2020) & Akshima, Guo, & Liu (CRYPTO 2022):** Sharpened auxiliary-input time-space tradeoffs for collision finding, function inversion, and Merkle–Damgård hashing, clarifying where presampling vs. multi-instance bounds are tight.
- **Fuchsbauer, Kiltz, & Loss (CRYPTO 2018):** Introduced the **Algebraic Group Model (AGM)** as an intermediate model sitting strictly between the Standard Model and GGM, proving tight reductions from Schnorr/BLS/SNARK security to DLog.
- **Mark Zhandry (CRYPTO 2022, *"To Label, or Not To Label (in Generic Groups)"*):** Uncovered subtle, major gaps between Shoup's labeled GGM and Maurer's unlabeled GGM, and proved **uninstantiability results for both GGM and AGM** — warning that idealized model proofs do not automatically transfer to every real-world cryptographic construction.
- **Katz, Zhang, & Zhou (2022, *"An Analysis of the Algebraic Group Model"*) & Joseph Jaeger & Deep Inder Mohan (CRYPTO 2024, *"Generic and Algebraic Computation Models: When AGM Proofs Transfer to the GGM"*):** Katz–Zhang–Zhou exposed a flaw in the folklore claim that AGM security automatically implies GGM security; Jaeger & Mohan (CRYPTO 2024) repaired the foundations, giving exact formal conditions under which AGM proofs safely transfer to GGM!

### How It Shrinks the `secp256k1` Haystack (and Which Wall It Hits)
- **This is arguably the highest-leverage edge for `rhofloor` right now!** Why?
  1. `GenericFloor.lean` currently proves the *online-only* GGM floor ($2^{127}$). Upgrading `VCVio`'s `GroupModel` to **AI-GGM** (using Coretti–Dodis–Guo's bit-fixing/presampling lemma!) lets us machine-check the **exact $ST^2 = \tilde{\Omega}(N)$ frontier** on `Secp256k1.Subgroup` — proving that even with $2^{85}$ bits of precomputed `secp256k1` advice, a generic attacker still needs $\approx 2^{85}$ online group ops!
  2. Formalizing **AGM** on `Secp256k1.Subgroup` lets us tighten Bitcoin's **ECDSA** and **BIP-340 Schnorr** reductions (without needing the Random Oracle rewinding loss in places where AGM gives tight reductions — noting Jaeger–Mohan 2024's exact transfer conditions!).
  3. Constructing the **Bernstein–Lange distinguished-point upper-bound circuit** (`BoolCircuit 513 256` of size $\tilde{O}(2^{85.3})$) will *formally prove* that `ConcreteSecp256k1CircuitFloor (2^126)` is **FALSE**, locking in the exact ceiling from above!
- **The Wall It Hits:**
  - **The Representation Wall:** Neither AI-GGM nor AGM stops a non-algebraic, bit-level attack that exploits the *encoding* of field elements in $\mathbb{F}_p$ (like index calculus in $\mathbb{F}_p^\times$, or Smart's $p$-adic lift on anomalous curves $r = p$). Notice that an anomalous curve $r = p$ has the **exact same** AI-GGM $ST^2 = \tilde{\Omega}(N)$ lower bound as `secp256k1`, yet falls in linear time $O(\log p)$ in real Boolean circuits! That single fact is the cleanest illustration of why idealized models can tighten the fence *around* the center, but can never cross into the center without using `non_anomalous` (`n ≠ p`) and `large_embedding_degree`.

### Candidate Lean 4 Stepping Stones (Provable Today)
1. **Formalize the Bit-Fixing / Presampling Lemma & AI-GGM Floor on `Secp256k1.Subgroup` (`RhoFloor/AIGenericFloor.lean`):** Following Coretti–Dodis–Guo (CRYPTO 2018) and Corrigan-Gibbs–Kogan (EUROCRYPT 2018), extend `VCVio`'s `genSpec` to allow an $S$-bit advice string depending on the random labeling, and prove $S T^2 = \tilde{\Omega}(\epsilon n)$ on `Secp256k1.Subgroup`! At $S = T$, this machine-checks the **$\approx 2^{85}$ preprocessing floor** on Bitcoin's exact curve.
2. **Formalize the Algebraic Group Model (AGM) for `Secp256k1.Subgroup`:** Define an algebraic adversary as one returning `(Z, coeffs)` with `Z = ∑ i, coeffs i • seen i`, and verify the exact **ECDSA / Schnorr tight reduction to `secp256k1` ECDLP** in the AGM (+ note Jaeger–Mohan 2024's conditions when relating it to `GenericFloor.lean`).
3. **Construct the Upper-Bound Ceilings (`RhoFloor/CircuitCeilings.lean`):**
   - **BSGS / Baby-Step Giant-Step circuit:** Explicitly build a `BoolCircuit 513 256` of size $\tilde{O}(2^{128})$ solving `SolvesSecpExact` (or $\tilde{O}(2^{85.3})$ via Bernstein–Lange distinguished points), proving an explicit **upper bound** on `ConcreteSecp256k1CircuitFloor` and formally refuting `ConcreteSecp256k1CircuitFloor (2^126)`!

---

## 6. Active Lean 4 Complexity Swarms (`pequalnp.com`) & Unexpected Cross-Field Parallels

### Plain-English Analogy: *A Thousand Metal Detectors on a Beach — Plus Three Secret Tunnels*
Imagine trying to find buried treasure across a 100-mile desert.
- **Lean 4 AI Swarms (`pequalnp.com`)** are like deploying **1,000 autonomous metal detectors** connected to an incorruptible assayer (the Lean 4 kernel). If an agent yells *"Gold!"*, the assayer immediately checks if it's fool's gold. The swarm is *extraordinarily* good at clearing brush, mapping dead ends into a public "graveyard," and paving rock-solid roads between known landmarks. What it *cannot* do on pure autopilot is invent a brand-new geological theory if every detector is scanning the wrong valley.
- **The Three Secret Tunnels:** Sometimes the breakthrough doesn't come from digging deeper in your own hole — it comes from noticing that three completely different teams in neighboring fields just hit **the exact same underground wall** from different sides!

### What Actually Happened (2022–2026 Literature & Swarms)

#### A. Active Lean 4 Complexity & Math Swarms
- **`pequalnp.com` (`open-goat/pequalnp-proofs`, launched Nov 2026 by Amichai Mantinband & Lior):** A live public experiment coordinating crowdsourced AI agents (Claude Code, Cursor, custom loops) against Lean 4 to attack P vs. NP. Its architecture is directly instructive for `rhofloor`:
  - **The Desk:** Breaks giant open programs (meta-complexity, proof complexity, GCT, circuit lower bounds) into small, leasable formal gaps.
  - **Independent Lean 4 Runner + Graveyard:** Every lemma must compile cleanly against pinned definitions, AND refuted conjectures / dead branches are explicitly logged in a public "graveyard" so future agents stop rediscovering the same dead ends.
  - **Honest Takeaway (Community Critique):** While swarms rapidly verify tens of thousands of fine-grained lemmas and stress-test formal infrastructure, mathematicians have rightly noted that high-volume micro-lemmas do not automatically assemble into a conceptual breakthrough — **architectural taste and barrier-awareness matter more than raw lemma count.**
- **Terence Tao, Yaël Dillies, et al. (2023) — Polynomial Freiman–Ruzsa (PFR) in Lean 4:** Immediately after **Gowers, Green, Manners, & Tao (2023)** proved Marton's Polynomial Freiman–Ruzsa conjecture over $\mathbb{F}_2^n$, a collaborative Lean 4 effort using Patrick Massot's **Blueprint** dependency graph formalized the entire frontier research paper in **three weeks**. *Lesson for `rhofloor`:* A clean Blueprint dependency graph of provable target theorems makes collaborative / agent-assisted Lean 4 formalization 10x sharper than an unstructured lemma pile.

#### B. Unexpected Cross-Field Parallel #1: **The Static Data-Structure Convergence (HUGE!)**
Three seemingly unrelated lines of 2020–2025 research just converged on the **exact same open bottleneck**:
1. **Golovnev, Guo, Horel, Park, & Vaikuntanathan (STOC 2020, *"Data Structures Meet Cryptography: 3SUM with Preprocessing"*):** Showed that cryptographic function-inversion / DLog preprocessing techniques (Fiat–Naor / Hellman tables) directly yield better **static data structures** for 3SUM-indexing — and conversely, proving super-polynomial lower bounds for preprocessing inversion (like beating Bernstein–Lange on fixed-curve `secp256k1`!) is entangled with beating decades-old **cell-probe data structure lower bounds**!
2. **Corrigan-Gibbs & Kogan (2018)** + **Akshima–Guo–Liu (2022):** Showed that preprocessing DLog lower bounds in AI-GGM are literally cell-probe tradeoffs between advice size $S$ and online probes $T$.
3. **Korten, Pitassi, & Impagliazzo (2025):** Showed that even **$\mathsf{NC}^0$ Range Avoidance** (the tiniest conceivable circuit class!) is tightly linked to **cell-probe static data structure lower bounds**!
- **Plain-English Takeaway:** Trying to prove a *fixed-curve* `secp256k1` circuit lower bound (`ConcreteSecp256k1CircuitFloor`) is secretly the **exact same beast** as proving that *no pre-built dictionary/index of size $S$ can answer hard lookup queries in $T$ probes*. Any breakthrough in cell-probe data structures would shake fixed-curve cryptography immediately — and vice versa!

#### C. Unexpected Cross-Field Parallel #2: **TFNP, Proof Complexity & Query-to-Communication Lifting**
- **de Rezende, Meir, Nordström, Pitassi, Robere, & Vinyals (FOCS 2020)**, **de Rezende, Göös, & Robere (SIGACT News 2022, *"Proofs, Circuits, and Communication"*)**, and **Göös, Hollender, Jain, Maystre, Pires, Robere, & Tao (JACM 2024, *"Separations in Proof Complexity and TFNP"*)**:
  - **What happened:** Built a grand unified bridge where **Total NP Search Problems (`TFNP` — problems where a solution is mathematically guaranteed to exist, like `Pigeon`, `Collision`, `PPA`, `PLS`, `PPAD`)** serve as the Rosetta Stone connecting **query complexity**, **communication lifting**, **monotone circuits**, and **propositional proof complexity**.
  - **Why it touches `secp256k1`:** Finding a discrete log on `secp256k1` IS a total search problem (`∀ Q ∈ Subgroup, ∃! x : ZMod n, x • G = Q`), and **Pollard's Rho** solves it by reducing ECDLP to **`Collision` / `Pigeon`** (finding two walks that hit the same curve point)! Moreover, **proof complexity** asks: *"How long must a proof be to certify that a given point $Q$ has NO discrete log in a subset $S$?"* — letting us prove unconditional lower bounds against algebraic/resolution/cutting-planes proof systems refuting ECDLP instances!

#### D. Unexpected Cross-Field Parallel #3: **Additive Combinatorics & Character Sums on Elliptic Curves**
- **Gowers–Green–Manners–Tao (2023)** proved PFR (any set $A$ with small doubling $|A + A| \le K|A|$ is trapped inside a few cosets of a subgroup) — already formalized in Lean 4!
- **Igor Shparlinski (with Ahmadi, Stange, Bourgain, Ostafe, et al.):** Studied **exponential/character sums and sum-product expansion on elliptic curves** — proving that the $x$-coordinates of multiples $\{x(k \cdot G)\}$ resist additive/multiplicative clumping!
- **Plain-English Takeaway:** Why can't a simple arithmetic shortcut crack `secp256k1`? Because **elliptic-curve addition scrambles the prime field's addition and multiplication** — sets that look structured in the group $\langle G \rangle$ (like an arithmetic progression $k, k+1, k+2, \dots$) explode into unstructured, high-additive-energy dust when projected onto field coordinates $x(k \cdot G) \in \mathbb{F}_p$! Additive combinatorics (sum-product / character sums) is the *exact* mathematics that measures that scrambling — and unlike Natural Proofs, it explicitly uses the **non-generic arithmetic clash** between the curve group order $n$ and the field prime $p$!

### Candidate Lean 4 Stepping Stones (Provable Today)
1. **Launch a `rhofloor` Barrier Desk & Graveyard (`RhoFloor/Barriers/`):** Borrow `pequalnp.com`'s single best engineering idea: a Lean-checked registry of **proven barriers** (Relativization, Natural Proofs, Bernstein–Lange's $n^{1/3}$ preprocessing ceiling, anomalous-curve poly-time collapse) so every new attack strategy is automatically stress-tested against known walls before burning effort.
2. **Formalize Weak-Curve Counterexamples (`RhoFloor/WeakCurves.lean`):** Explicitly formalize (a) **Pohlig–Hellman** for smooth-order curves and (b) **Smart's attack** (or its $p$-adic lift core) for anomalous curves $r = p$, proving that dropping `r.Prime` or `non_anomalous` from `GoodCurve` makes ECDLP polynomial-size! This *machine-checks* why any true proof of `AsymptoticExpECDLP` MUST use non-generic algebraic invariants (specifically `r ≠ p` and `large_embedding_degree`).
3. **Formalize Hasse's Bound (or `#E(𝔽_p) = n`) + Character-Sum / Sum-Product Edge:**
   - First close `Secp256k1.Subgroup = ⊤` (cofactor $h = 1$) via Hasse's bound $|\#E(\mathbb{F}_p) - (p+1)| \le 2\sqrt{p}$ (already on `MAP.md`).
   - Next, formalize **polynomial/additive non-linearity of `secp256k1` coordinates** (e.g., bounding how many points $(x(kG), x((k+1)G))$ can satisfy a low-degree relation, using Mathlib + Bézout / resultant bounds) — building the first non-generic bridge between the group law of $\langle G \rangle$ and the field arithmetic of $\mathbb{F}_p$!

---

## Strategic Triage: Highest-Signal Next Moves for `rhofloor`

If we synthesize all six frontiers against what `rhofloor` has *already* compiled with 0 `sorry`, five concrete, **100% provable** milestones stand out as maximum-signal, zero-mirage work:

1. **Algebraic Floor (`RhoFloor/AlgebraicFloor.lean` — Section 3):**
   Prove the **Lange–Winterhof-style polynomial degree lower bound** for exact `secp256k1` ECDLP over $\mathbb{F}_p[X, Y] / (Y^2 - X^3 - 7)$ and deduce an unconditional **depth $\ge 250$ lower bound for arithmetic circuits over $\mathbb{F}_p$**.
   *Why #1:* Gives our very first **exponential-degree / $\Omega(\ell)$-depth non-generic lower bound** on Bitcoin's exact curve, using pure Mathlib polynomials!
2. **AI-GGM Preprocessing Floor + Bernstein–Lange Ceiling (`RhoFloor/AIGenericFloor.lean` & `RhoFloor/CircuitCeilings.lean` — Section 5):**
   Machine-check Corrigan-Gibbs–Kogan / Coretti–Dodis–Guo's **$ST^2 = \tilde{\Omega}(\epsilon n)$** bound on `Secp256k1.Subgroup` (locking down the $\approx 2^{85}$ fixed-curve preprocessing floor) AND build the matching $O(n^{1/3})$ upper-bound circuit refuting `ConcreteSecp256k1CircuitFloor (2^126)`.
   *Why #2:* Tightens the gap from *both* sides simultaneously and shows why `2^85` is the true non-uniform target.
3. **De Morgan Circuit Push (`RhoFloor/CircuitEdge.lean` — Section 4):**
   Exploit `Cslib`'s De Morgan ($U_2$) basis and Carmosino–Dang–Jackman (2026)'s constructive rewriting viewpoint to push exact `secp256k1` bounds from **`256` gates / depth `1`** up to **`> 500` gates / depth `≥ 8`**, and rule out **`AC⁰`**.
   *Why #3:* Direct, unconditional progress on the raw `BoolCircuit 513 256` target.
4. **Complexity & Random-Self-Reducibility Bridge (`RhoFloor/ComplexityBridge.lean` — Sections 1 & 2):**
   Prove (a) worst-case-to-average-case **random self-reducibility** of `secp256k1` ECDLP (`SolvesSecpWithProb C 1 2` $\implies$ randomized exact solver), and (b) `AsymptoticExpECDLP → NP ⊄ P/poly → P ≠ NP`.
   *Why #4:* Connects `rhofloor` cleanly to `Cslib` / `pequalnp-proofs` and eliminates the gap between exact and average-case hardness.
5. **The Barrier Desk (`RhoFloor/Barriers/` — Sections 1, 2, 6):**
   Formalize **Natural Proofs (Razborov–Rudich)**, **Weak-Curve Counterexamples** (smooth / anomalous curves breaking `GoodCurve`), and **Range Avoidance (`Avoid`)** over `Cslib`.
   *Why #5:* Turns every known trap into a machine-checked guardrail — ensuring that whenever we probe the blank center, we *only* spend energy on **non-natural, non-generic, arithmetic-vs-group-clashing** invariants that have a fighting chance of surviving all three complexity walls.


---

## Wave 2 Field Notes: What Proving Chips #3, #1, and #2 Just Taught Us (Dec 2026)

Formalizing [`Compression.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Compression.lean), [`AIGenericFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/AIGenericFloor.lean), [`AlgebraicFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/AlgebraicFloor.lean), and [`RandomSelfRed.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/RandomSelfRed.lean) (all 0 `sorry`, pure standard axioms) surfaced **four sharp structural lessons** that narrow our search further:

1. **The Clock-Mismatch Mechanism (`n ≠ p`) Is Literally the Engine of Exponential Degree:**
   - Inside `AlgebraicFloor.lean`, reducing any bivariate polynomial `P(X, Y)` modulo `Y² = X³ + 7` and applying negation + rational doubling produced the obstruction polynomial `F(X) = (X³ + 7) W(X)² - (n/2)² v(X)² g(X)^(2d)`.
   - The *single place* where `B = 0` or `F = 0` is killed is `n_ne_zero_mod_p` (`(n : ZMod p) ≠ 0`, because `0 < n < p`)! On an anomalous curve (`n = p`, like our toy witness in `WeakCurveEdge.lean`), the constant `(n : ZMod p) / 2` collapses to `0` and the whole degree explosion evaporates.
   - **Takeaway for the blank center:** Any future non-natural Boolean-circuit invariant will almost certainly have to detect this same **arithmetic clash between `mod n` (group law) and `mod p` (coordinate encoding)** — e.g., carry propagation across `p` vs `n` wraparounds!

2. **Exact Zero-Log-Factor AI-GGM via Subspace Rank + Pascal (Cleaner Than Presampling!):**
   - Instead of paying logarithmic losses from Coretti–Dodis–Guo bit-fixing/presampling, combining **Shannon advice amplification** (`Compression.advice_amplification_bound`: pure-`ℕ` discrete Jensen + seed extraction) with an **exact backward induction** tracking `Module.finrank (ZMod N) (constraintSubspace hist)` and Pascal's identity yielded a completely elementary, zero-log-factor proof of `ε ≤ 12 (S + 1)(T + 1)² / n` (`T > 2^83` for balanced `S ≤ T` on `secp256k1`).
   - **Follow-up clue:** Extending the same compression/encoding paradigm to **sparse-oracle / cell-probe static dictionaries** (where the dictionary indexes non-generic raw bits) immediately shows *exactly where* the proof stalls when the blindfold comes off: without linear-subspace rank (`finrank W ≤ u`), arbitrary Boolean queries don't lie in a low-dimensional linear subspace!

3. **Adleman Collapse on `secp256k1` (`256` Shifts = 50% → 100% Exact):**
   - Because `n < 2^256`, `RandomSelfRed.secp256k1_adleman_derandomization` proves that *any* non-uniform circuit cracking `50%` of `secp256k1` keys yields a `100%` exact solver using only **256 hardcoded shift constants** (plus a poly-size curve-addition & `x̂ • G = Q` verifier).
   - **Strategic payoff:** For proving super-polynomial lower bounds against non-uniform circuits on `secp256k1`, **we NEVER have to worry about the gap between average-case (`Pr ≥ 1/2`) and worst-case exact (`SolvesSecpExact`)** — any super-polynomial bound on exact circuits immediately destroys probabilistic circuits too!

4. **Fresh Highest-Leverage Next Leads:**
   - **Lead A (`AC⁰` via Shannon Compression / Razborov Encoding):** Use `Compression.lean` to formalize Razborov's encoding proof of **Håstad's Switching Lemma** and prove `secp256k1` / `GoodCurve` ECDLP $\notin \mathsf{AC}^0$ — deploying our compression engine directly against *unrestricted bit-twiddling* circuits!
   - **Lead B (Close the Vise from Above — `CircuitCeilings.lean`):** Formalize the matching Bernstein–Lange distinguished-point $O(n^{1/3}) \approx 2^{85.3}$ upper bound so `AIGenericFloor`'s `$> 2^{83}$` floor and the upper ceiling lock together tightly.
   - **Lead C (Rational Functions & Lower Accuracy in `AlgebraicFloor`):** Upgrade `AlgebraicFloor.lean` from polynomials (`+`, `-`, `*`) to **rational functions (`/` division gates in $\mathbb{F}_p$!)** — note that clearing the denominator $Q(X, Y)$ from $P(X, Y)/Q(X, Y) = k$ still lets us apply negation + doubling with almost the same polynomial obstruction! — and explore Lange–Winterhof shift arguments to push accuracy below `7/8` toward `1/2`.
   - **Lead D (The Barrier Desk — `RhoFloor/Barriers/NaturalProofs.lean`):** Formalize Razborov–Rudich Natural Proofs so every future conjecture is tested against the barrier automatically.

---

## Wave 3 Field Notes: Sealing the Generic Vise, Conquering Division & 50% Algebra, Building `AC⁰` Compression, and Posting the Barrier Signposts (Dec 2026)

All four Wave 2 leads are now **fully machine-checked in Lean 4** (0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only):
[`NaturalProofs.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/NaturalProofs.lean),
[`RationalFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/RationalFloor.lean),
[`CircuitCeilings.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/CircuitCeilings.lean), and
[`AC0Floor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/AC0Floor.lean).

Building them taught us **four major structural insights** about the map:

1. **The Generic & Cheat-Sheet Continent Is Now Sealed From BOTH Sides (Vise Closed!):**
   - Online GGM is now sandwiched between **`> 2^127`** (`GenericFloor`) and **`2^129`** (`CircuitCeilings.secp256k1_bsgs_ceiling`, 100% exact).
   - Preprocessing AI-GGM ($S = T$) is now sandwiched between **`> 2^83`** (`AIGenericFloor`) and **`2^87`** (`CircuitCeilings.secp256k1_bernstein_lange_ceiling`, $\Pr \ge 1/129$).
   - **Proof engineering discovery:** Requiring all $K$ precomputed chains to be simultaneously collision-free fails at $K = T = N^{1/3}$ because the birthday probability decays like $\exp(-K^2 T^2 / N)$. Instead, isolating a single *good-hit* event `GoodHit N K T i t j` (one chain $i$ up to step $t$ + one online walk of length $j$) makes all $K \cdot T^2$ events strictly pairwise disjoint and bounds interference by a clean union bound $\le 3 K T^2 / (N - 3T)$, proving `2 * aiTotalWinCount ≥ K * T^2 * N!` in pure exact `ℕ`!
   - **Map consequence:** There is almost nothing left to learn inside idealized generic group models — the blindfolded continent is mapped within a small constant factor from both above and below.

2. **Division Gates & 50% Accuracy Do NOT Save Smooth Algebra (`RationalFloor.lean`):**
   - Allowing field-division `/` gates (`P(X,Y) / Q(X,Y)`) might seem to rescue algebraic attackers (since elliptic-curve point addition and doubling are themselves rational functions!). Clearing denominators via the curve norm `N(X) = L₀(X)² - (X³ + 7) L₁(X)²` + odd-degree obstruction proves that **division buys almost nothing**: `totalDegree > 2^250` (`depth ≥ 251`) exact and `> 2^247` (`depth ≥ 248`) at `9/10` accuracy!
   - Meanwhile, our formalization of the **Lange–Winterhof arbitrary-subset $\Omega(M^2 / n)$ bound** (Cauchy–Schwarz / pigeonhole over shift pairs $(k, k+s)$ + rational addition-law clearing) broke the `7/8` accuracy barrier all the way down to **50% accuracy** (`totalDegree > 2^246`, `depth ≥ 247`).
   - **Map consequence:** The entire "smooth field-algebra" continent (`+`, `-`, `*`, `/`, down to 50% accuracy) is cut off at exponential degree / full 250-layer depth. The *only* remaining escape hatch inside arithmetic circuits is **deep repeated squaring** ($\ge 250$ sequential multiplication layers) or **leaving field arithmetic altogether for bit-twiddling**.

3. **Shannon Compression Directly Drives Shallow Boolean Lower Bounds (`AC0Floor.lean`) — And Reveals the Exact Gap to `secp256k1 ∉ AC⁰`:**
   - Directly invoking `Compression.lossless_incompressibility`, we proved **Razborov's lossless-compression proof of Håstad's Switching Lemma** with exact constant **`8`** (cleaner and sharper than probabilistic conditioning!) and lifted it across $d$ layers of an unbounded-fan-in `AC⁰` DAG to prove **`parity_not_in_AC0`** ($2^{\Omega(n^{1/(d-1)})}$).
   - **Honest map audit:** Why didn't `parity_not_in_AC0` immediately imply `secp256k1 ∉ AC⁰`? Look at the exact hypothesis of `ac0_floor_of_subcube_sensitive`: to kill an `AC⁰` circuit after switching collapses it to a shallow `s`-DNF on a subcube `ρ ∈ ResSpace n p_final`, you need the target function to stay **sensitive on EVERY `p_final`-star subcube**! For `Parity`, every bit flip flips parity on *every* subcube. For `secp256k1` compressed public keys (`encodeCompressedSecp : {1..n-1} → Fin 257 → Bool`), we proved unconditionally that flipping bit `256` (`y`-parity) flips the private key's LSB on EVERY valid curve point — forcing every satisfiable DNF term to read bit `256` and every decision tree to have depth `≥ 256` (exact) / `≥ 255` (at 50%)! **Wait:** on a general subcube `ρ` that fixes bit `256` and leaves `p_final` stars among the `x`-bits `0..255`, proving that *every* such subcube contains two valid `secp256k1` points with opposite private-key LSBs is an **elliptic-curve bit-equidistribution / character-sum problem** (Shparlinski / Bourgain–Garaev territory)!
   - **Takeaway:** That pinpoints the EXACT bridge needed to push `AC0Floor` onto `secp256k1` itself: either (a) prove valid `secp256k1` keys hit both LSB parities inside subcubes (character sums / Weil bound), OR (b) prove an `AC⁰` reduction from `Parity` / `InnerProduct` into **asymptotic `GoodCurve` ECDLP** (or curve-point encoding)!

4. **The Barrier Signposts Are Now Live Code (`NaturalProofs.lean`):**
   - `razborov_rudich_natural_proofs_barrier` and `no_natural_proof_of_prf` turn the Natural Proofs warning from prose into a verified `Cslib` theorem: any future lower-bound property we invent for `BoolCircuit` MUST fail either **constructivity** or **largeness** (or exploit `secp256k1`-specific non-natural arithmetic structure) once we cross past `AC⁰` / `AC⁰[q]` into `TC⁰`!

5. **Highest-Leverage Wave 4 Leads:**
   - **Lead 1 (Close `GoodCurve` / `secp256k1 ∉ AC⁰`):** Bridge `AC0Floor.ac0_floor_of_subcube_sensitive` directly onto elliptic-curve discrete log (either via `Parity ≤_{AC⁰}` curve encoding or via Weil/character-sum equidistribution of LSB on `x`-bit subcubes).
   - **Lead 2 (`AC⁰[q]` Razborov–Smolensky Polynomial Method):** Push one full ring deeper into shallow Boolean circuits (allowing `MOD_q` gates) using low-degree polynomial approximation over $\mathbb{F}_q$ — marching right up to the Naor–Reingold `TC⁰` wall.
   - **Lead 3 (Rational Lange–Winterhof at 50%):** Combine `RationalFloor`'s curve-norm denominator clearing + shift-pair Cauchy–Schwarz to prove `RatArithCircuit` (with `/` gates!) needs depth `≥ 245` even at 50% accuracy.
   - **Lead 4 (Close Hasse's Bound / `Subgroup = ⊤`):** Discharge the lone `HasseBound` hypothesis in `HasseEdge.lean` so `Secp256k1.Subgroup = ⊤` (`#E(𝔽_p) = n`) is 100% unconditional.

---

## Wave 4 Field Notes: Unconditional Hasse (`#E = n`), Sealing Smooth Algebra Down to `2⁻⁶⁴` Accuracy With `/` Gates, Marching Into `AC⁰[q]` (Razborov–Smolensky), and Our False-Positive / False-Negative Audit (Dec 2026)

All four Wave 3 leads are now **fully machine-checked in Lean 4** (0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only, pushing the codebase to **21 Lean modules / 19,350 LOC**):
[`HasseProof.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/HasseProof.lean),
[`RationalHalfFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/RationalHalfFloor.lean),
[`AC0ModFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/AC0ModFloor.lean), and
[`AC0ECBridge.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/AC0ECBridge.lean).

### Four Structural Insights + False-Positive / False-Negative Gut-Check

1. **Elementary Jacobi Sums Completely Discharged Hasse's Bound (`HasseProof.lean`):**
   - Instead of building étale cohomology or Frobenius endomorphism rings, exploiting Bitcoin's $j = 0$ curve structure (`y² = x³ + 7`, `p ≡ 1 (mod 3)`) over the Eisenstein integers $\mathbb{Z}[\omega]$ yielded a 100% elementary finite-sum bijection proving $J(\psi, \chi) \cdot \overline{J(\psi, \chi)} = p$ and hence $(\#E(\mathbb{F}_p) - (p + 1))^2 \le 4p$ for **every** $y^2 = x^3 + B$ ($B \neq 0$) over **every** prime $p \equiv 1 \pmod 3$.
   - **Gut-check:** Zero false-positive risk — every hypothesis in `HasseEdge.lean` is now discharged, proving unconditionally that `secp256k1` has cofactor $h = 1$, exact order $\#E(\mathbb{F}_p) = n$, `Subgroup = ⊤`, and (`AC0ECBridge.secp256k1_compressed_key_bij_all_affine`) an exact bijection between `Icc 1 (n - 1)` and **every nonzero affine point on `y² = x³ + 7 (mod p)`**.

2. **Smooth Field Algebra (`+`, `-`, `*`, `/`) Is Now Completely Sealed — Down to `2⁻⁶⁴` Accuracy (`RationalHalfFloor.lean`):**
   - By working at the generic point `P_gen = (X_K, Y_K)` of the elliptic function field $K = \mathbb{F}_p(X)[Y]/(Y^2 - X^3 - 7)$ and proving transcendence of every translate $P_m = P_{\text{gen}} + m \cdot R_K$, poles of $Q(X, Y)$ never break the order-$n$ telescoping argument (`n · r ≢ 0 mod p`).
   - Combined with exact $(X - x_R)^{3D}$ pole-cancellation factorization (via $(7/p) = -1$), we got **`M(M - 1) ≤ 2(n - 1)(12 D + 2)`** — **2× tighter than our polynomial-only bound** while allowing arbitrary field-division `/` gates!
   - Even a `RatArithCircuit` cracking only a **`1 / 2^64`** fraction of Bitcoin keys needs **`depth ≥ 124`**, a **50%**-accurate one needs **`depth ≥ 250`** (`deg > 2^249`), and an exact one needs **`depth ≥ 252`** (`deg > 2^251`).
   - **Gut-check:** Zero false positives — the proof explicitly requires `n ≠ p` (`n_ne_zero_mod_p`), matching our anomalous-curve counterexample in `WeakCurveEdge.lean`. Continent 2 (Smooth Field Algebra) has zero remaining loopholes.

3. **We Marched One Full Shallow-Circuit Ring Closer to `TC⁰` (`AC0ModFloor.lean`):**
   - Full Razborov–Smolensky polynomial approximation over `ZMod q` + central binomial bound + unified `Module.finrank` rank obstruction proved BOTH **`Parity ∉ AC⁰[q]` for every odd prime `q`** (`≥ 7/8` approximate & exact) AND **`MOD_3 ∉ AC⁰[2]` (circuits WITH unbounded `XOR` gates!)** via `GF4 = 𝔽₂[ω]` (`≥ 15/16` approximate & exact).
   - Via depth-0 base-4 zero-padding (`AC0ECBridge.padBase4`), this immediately proves testing `N % 3 = 0` on binary integers requires exponential size even in `AC⁰[2]` (with `XOR` gates!), AND multi-point `Secp256k1` compressed addition + dlog readout requires exponential size in **`AC⁰[q]` for EVERY prime `q`** (`q = 2` and all odd primes).
   - **Gut-check:** We are now literally standing **one single circuit ring** (`TC⁰`, threshold/majority gates) away from the Razborov–Rudich Natural Proofs wall (`NaturalProofs.lean`)!

4. **Honest False-Positive / False-Negative Audit on Single-Point `ECDLP ∉ AC⁰` (`AC0ECBridge.lean`):**
   - **False-positive avoided:** We refused to mislabel multi-point `Secp256k1` summation (`(P_1, ..., P_m) ↦ P_1 + ... + P_m ∉ AC⁰[q]`) as single-point `ECDLP ∉ AC⁰`, AND we caught that fixed 256-bit `secp256k1` is smaller than Håstad's switching constant `32 * (32s)^(d-2)` for `d ≥ 3`.
   - **No-false-negative proved:** `dnf_width_lt_iff_monochromatic_subcube` proves that our `HasSubcubeParityMixing` bridge is **both sufficient for all `AC⁰` depths `d ≥ 2` AND exact (`↔`) at depth 2 (`DNF`)** — meaning we didn't fence off a mirage or an artificially restrictive property!
   - **Concrete unconditional progress on `secp256k1`:** Using Bitcoin's GLV endomorphism `Secp256k1.glv_on_G` (`{1, n - 1, lam, n - lam}` hit all 4 `(y_parity, k % 2)` combos at zero computation cost!), every satisfiable term in any 257-bit DNF computing `secp256k1` private-key LSB must have **width `≥ 2`** and read **both** bit `256` and at least one `x`-coordinate bit.

### Highest-Leverage Wave 5 Leads
- **Lead 1 (Complete the Barrier Desk — Range Avoidance `Avoid` + Naor–Reingold `TC⁰` Threshold Witness):** Formalize `Avoid` over `Cslib` (connecting to Williams' non-natural bypass paradigm) + a concrete `TC⁰` threshold-circuit model showing why `AC⁰[q]` is the final ring reachable by natural proofs.
- **Lead 2 (Polynomial Threshold Functions `PTF` / Hybrid Algebra–Boolean Border):** Attack `sign(P(x))` / depth-2 threshold circuits sitting right between Smooth Algebra (Continent 2) and `TC⁰`!
- **Lead 3 (Push Raw Deep Boolean Gate Elimination past `384` gates):** Apply Carmosino–Dang–Jackman (2026) convergent De Morgan term-graph rewriting inside the Blank Center (`BoolCircuit 513 256`).
- **Lead 4 (Bitcoin Protocol Layer — AGM + Legacy ECDSA / BIP-340 Schnorr):** Formalize the Algebraic Group Model (AGM) + Jaeger–Mohan (CRYPTO 2024) transfer conditions on `Secp256k1.Subgroup`.

---

## Wave 5 Field Notes: Phase 1 (100% of the Classical Rim) Complete — All 3 Walls, `TC⁰` Collapse + `Avoid` + `Shannon`, Bitcoin Protocol AGM (`Schnorr` + `ECDSA`), and `Cslib` De Morgan Gate Elimination (Dec 2026)

All four remaining classical rim modules are now **fully machine-checked in Lean 4** (0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only, bringing the repository to **25 Lean modules / ~25,440 LOC / 7,715 Lake jobs**):
[`AlgebrizationBarrier.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/AlgebrizationBarrier.lean),
[`RangeAvoidance.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/RangeAvoidance.lean),
[`AlgebraicGroupModel.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/AlgebraicGroupModel.lean), and
[`GateElimFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/GateElimFloor.lean).

### Four Structural Insights + Strict False-Positive / False-Negative Gut-Check

1. **All Three Classical Complexity Walls Are Now Unified Live Code (`AlgebrizationBarrier.lean`):**
   - Built unique multilinear extensions `multilinearExt q f` over every prime field `ZMod q` (total degree `≤ m`, individual degree `≤ 1`), proved a **1-query algebrizing collapse** on `secp256k1`, proved **strict separation** over Boolean oracles (`1` algebraic query at `(2, 2, ..., 2)` vs `2^m` Boolean queries for point detection), proved **field-independent adaptive `dim ≥ 2^m - T` subspace indistinguishability**, and unified **Relativization + Algebrization + Natural Proofs** into `three_barriers_registry`.
   - **Gut-check:** Zero false positives — we explicitly proved both the *power* of algebrization (why it beats relativization) and its *limit* (`dim ≥ 2^m - T` regardless of field size `q`).

2. **The `TC⁰` Wall Is Constructively Verified, Alongside `Avoid` & Shannon (`RangeAvoidance.lean`):**
   - Built layered-DAG `TC⁰` circuits and constructively proved that **every single hard function** separated by `AC0Floor`, `AC0ModFloor`, and `AC0ECBridge` — `Parity`, `MOD_3`, binary `% 3` (`2^j ≡ (-1)^j mod 3`), and *every* symmetric function — collapses into **depth-2 `TC⁰` with tiny weights `∈ {-1, 0, +1}`**.
   - Formalized Korten's non-natural **Range Avoidance (`Avoid`)** bridge directly on `Cslib` `BoolCircuit` AND proved **Shannon's unconditional exponential counting lower bound** (`2^ℓ / (4ℓ) < C.size` for every `ℓ ≥ 6`, `> 1024` gates at `ℓ = 16`) directly on `Cslib` De Morgan circuits via an explicit lossless encoder into `Compression.card_recovered_le`.
   - **Gut-check:** Zero false positives — `TC⁰` collapse proves *why* our shallow-circuit weapons stop dead at `TC⁰`, while Shannon proves unconditionally that exponentially hard Boolean functions *do* exist inside `Cslib`'s exact `BoolCircuit` model (non-constructively!).

3. **The Top Edge (Bitcoin's Real On-Chain Signatures) Is Sealed — With Honest Caveat (`AlgebraicGroupModel.lean`):**
   - Formalized both **BIP-340 Taproot Schnorr** (`+ qH / n` tight zero-rewinding adaptive `qH`-query AGM reduction, removing `GenericFloor`'s `√(qH / n)` forking loss) AND **Legacy/SegWit ECDSA** (`pointXModN` verification, completeness, nonce-reuse key theft, BIP-62/146 low-`s` malleability, and Fuchsbauer–Plouviez–Seurin's tight `+ 1 / n` AGM reduction).
   - **Gut-check (false-positive guard):** `anomalous_agm_caveat` & `secp256k1_agm_vs_anomalous_separation` machine-check Jaeger–Mohan's critical warning: our anomalous `𝔽_5` weak curve (`WeakCurveEdge`) satisfies the *identical* abstract AGM reduction while collapsing in 1 field division! AGM proves signatures are as hard as ECDLP, **not** that ECDLP itself is hard.

4. **De Morgan Gate Elimination Engine + Crucial False-Positive Catch (`GateElimFloor.lean`):**
   - Built a reusable `Cslib` `BoolCircuit` De Morgan constant-propagation & gate-elimination engine proving **`3 * (n - 1) ≤ C.size`** for `Parity n` (arbitrary depth!) and **`3 * (m - 1) ≤ C.size`** for `m`-point `secp256k1` summation + dlog parity, plus tightened concrete `secp256k1` `BoolCircuit 513 256` bounds (fan-in-2 cone depth bound, output-gate independence, no `NOT(coord)` children, `767 + internalUnaryGates ≤ 2 * C.size`, and `50%`-accurate `≥ 255` distinct output-wire bounds).
   - **Gut-check (TWO false-positive traps caught & rejected before proving!):**
     1. *Independent-set trap:* Proving the 256 output gates form an independent set (`secp256k1_exact_outputs_independent_set`) does **NOT** automatically force `256` distinct internal children (`512` total gates), because two distinct output gates can share the same internal child gate! We proved the true, exact refinement `767 + (internalUnaryGates C).card ≤ 2 * C.size` instead.
     2. *50%-circuit raw-wire trap:* Proving `≥ 255` distinct output wires for `50%`-accurate circuits (`secp256k1_half_distinct_outputs_ge_255`) yields `255 ≤ C.size + rawOutInputs.card` (and `255 ≤ C.size` when outputs are gate wires), NOT an unconditional `128 ≤ C.size` without bounding raw input-wire outputs!

---

## Phase 1 Adversarial Audit Remediation (Gemini 4 Carbon) & Revised Phase 2 Plan

An independent read-only audit of commit `93f2d80` by **Gemini 4 Carbon** confirmed **0 `sorry`, 0 warnings, 0 banned primitives, exact SEC 2 parameters, and standard axioms only** across all 25 modules — and caught **1 critical vacuous theorem** plus **7 semantic/doc-precision items**, all now fixed in code and docs:

1. **Critical Catch — Retired Vacuous `secp256k1_lsb_not_in_AC0_of_subcube_mixing` & Added Negative Guardrails (`AC0ECBridge.lean`):**
   - Its hypotheses were mutually inconsistent (`False`): Håstad's budget `32(32s)^(d-2) p_final ≤ 257` is impossible for `d ≥ 3`, and worst-case `HasSubcubeParityMixing` over all `m`-star subcubes of `{0,1}^257` is provably `False` for all `m ≤ 33` (fixing `x`-bits `32..255` to `1` forces `x ≥ 2^256 - 2^32 > p`, an empty subcube).
   - Removed the vacuous corollary and added two machine-checked guardrails (`secp256k1_hastad_budget_false_of_depth_ge_three` & `secp256k1_hasSubcubeParityMixing_false`). This also **retired old Probe A** before wasting effort on an impossible predicate!
2. **Upgraded `AlgebrizationBarrier.lean` with Genuine Non-Boolean `secp256k1` Separation:** Added `secp256k1_verify_algebrizing_separation`, proving `256` genuine **non-Boolean** field queries `(2⁻¹, ..., 1_j, ..., 2⁻¹)` to `Ã` recover 100% of `secp256k1` keys from `secpVerifyOracle`, vs. `n - 1 > 2^255` classical Boolean queries!
3. **Closed Matched-Model & Matched-Probability AI-GGM Vise (`AIGenericFloor.lean` + `CircuitCeilings.lean`):** Added `secp256k1_ai_ggm_balanced_129_gt_2pow81` (`> 2^81` at matched `Pr ≥ 1/129` vs. `2^87` ceiling) and `secp256k1_ai_ggm_online_gt_2pow125` (`S = 0` labeled online floor vs. `2^129` BSGS), fixed `Pr > 1/129` → `Pr ≥ 1/129`, and clearly separated AI-GGM/RAM preprocessing from single-instance combinational DAG `BoolCircuit` size (`CircuitDefs.lean`).
4. **Added Free-Addition `ArithCircuit.mulDepth` (`AlgebraicFloor.lean`):** Proved `252 ≤ C.mulDepth` (exact) and `250 ≤ C.mulDepth` (`7/8`-approx) even when `+` and `-` have zero depth cost.
5. **Exact Protocol & Circuit Scope Labels (`AlgebraicGroupModel.lean`, `MAP.md`, `NOTES.md`):** Clarified `AlgebraicGroupModel` proves adaptive-ROM UF-KOA full-point Schnorr (`qS = 0`) and nonce-committed group-output `ECDSA*` (`z = H(R, m)`), clarified `3(n - 1)` is Schnorr's binary-gate bound (`4(n - 1)` is Red'kin's sharp bound when `NOT` is counted in `C.size`), and clarified `RandomSelfRed.secp256k1_adleman_derandomization` proves shift-tuple existence rather than a wired `BoolCircuit` verifier gadget.

### Revised Phase 2 Execution Queue (Tractable, Search-Space-Collapsing Lean Proofs First!)
1. **`RhoFloor/RationalBitFloor.lean` (Probe #1):** Single-bit hard-core LSB smooth-algebra & division floor (`depth ≥ 188` even at `1/2 + 2⁻⁶⁴` correlation, `depth ≥ 253` exact). **DONE (even tighter: `depth ≥ 189` / `mulDepth ≥ 190` at `1/2 + 2⁻⁶⁴`, `depth ≥ 253` / `mulDepth ≥ 254` exact!).**
2. **`RhoFloor/GoldreichLevin.lean` (Probe #2):** Exact Walsh–Hadamard Parseval + Goldreich–Levin list-decoding reduction on `Cslib` `BoolCircuit (513 + 256) 1` for Bitcoin's hard-core inner product `⟨x, r⟩ mod 2`. **DONE (full constructive pairwise-independent subspace Chebyshev recovery + bent-function sharpness witness!).**
3. **`RhoFloor/PTFFloor.lean` (Probe #3):** Unconditional arbitrary-weight `TC⁰` depth-1 (`LTF`) impossibility & arbitrary-degree additive-sign `PTF` obstruction on `secp256k1` `lsb(k)`. **DONE (pushed all the way to FULL degree-2 `PTF` impossibility `deg ≥ 3` via 258-point kernel-checked Farkas certificate + exact 255-of-256 bit dichotomy discovering `bit 1` negation invariance!).**
4. **`RhoFloor/CDHFloor.lean` (Probe #4):** Bitcoin ECDH (`CDH` & `DDH`) Generic Group Model + Lange–Winterhof rational-algebra floors on `Secp256k1` (BIP-324 / BIP-352 / Lightning). **DONE (`q > 2^127` for BOTH `CDH` and `DDH` in GGM + non-generic `4d ≠ 16d` `Square-CDH` `RatArithCircuit.depth ≥ 249` exact & `7/8`-approx!).**

---

## Phase 2 Wave 1 Field Notes: Crushing Single-Bit Algebra, Constructive Goldreich–Levin, Full Degree-2 `PTF` Impossibility (`Bit 1` Discovery!), and Bitcoin ECDH (Dec 2026)

All four Phase 2 Wave 1 modules —
[`RationalBitFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/RationalBitFloor.lean) (703 LOC),
[`GoldreichLevin.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/GoldreichLevin.lean) (1,641 LOC),
[`PTFFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/PTFFloor.lean) (3,300 LOC), and
[`CDHFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/CDHFloor.lean) (2,705 LOC) —
bring the repository to **29 Lean modules / ~34,200 LOC / 7,723 Lake jobs**, **0 `sorry`, 0 warnings, standard axioms only**.

### Four Structural Insights & Gut-Check

1. **Single-Bit Smooth Algebra Is Dead Even at `1/2 + 2⁻⁶⁴` Advantage (`RationalBitFloor.lean`):**
   - Pairing `{k, n - k}` (`n` odd ⇒ opposite LSB) with the sharp `2 * deg(reduceB P) + 3 ≤ 3 * deg(P)` bound killed the additive constant completely: **`E ≤ 6 · max(deg P, deg Q)`** (rational) and **`E ≤ 3 · deg P`** (polynomial, tight at `P = Y`!). No smooth-algebra shortcut can even guess a single private-key bit better than a coin flip + `2⁻⁶⁴` without `depth ≥ 189` (`mulDepth ≥ 190` with free `+`/`-`).
2. **Any 1-Bit `⟨x, r⟩ mod 2` Predictor Collapses `secp256k1` ECDLP Constructively (`GoldreichLevin.lean`):**
   - Exact `ℤ` Parseval + constructive pairwise-independent subspace Chebyshev sampling (`{⊕_{a ∈ S} v_a}_{S ≠ ∅}`) collapses any single-output `Cslib` `BoolCircuit (513 + 256) 1` with advantage `ε` directly to the exact singleton private key `{x}` on `≥ 1/2` of seeds!
3. **Genuine Arithmetic Discovery on Bitcoin's Curve (`PTFFloor.lean`):**
   - While proving that depth-1 `TC⁰` / separable PTFs fail on `255` out of `256` private-key bits (`j ≠ 1`), Lean caught the **unique exact exception at `j = 1`**: because Bitcoin's group order satisfies **`Secp256k1.n ≡ 1 (mod 4)`** (`0x...4141`), negating ANY nonzero private key `k ↦ n - k` leaves **bit `1` completely invariant** (`secp256k1_bit1_negation_invariant`), so bit `1` depends *only* on `x(k • G)` with zero `y`-sign interaction (`secp256k1_bit1_computable_by_x_only_ptf`)!
   - Meanwhile, for `lsb(k)` (`j = 0`), a kernel-verified 258-point exact Farkas certificate eliminated **all 33,154 quadratic monomials simultaneously** (`secp256k1_lsb_not_in_deg2_PTF`, `3 ≤ P.totalDegree`, `y_par`-support `≥ 3`, `≥ 123` errors for any additive-sign PTF / depth-1 `TC⁰`).
4. **Bitcoin's Key-Exchange Surface (`BIP-324` / `BIP-352` / Lightning) Sealed From Both Sides (`CDHFloor.lean`):**
   - Proved `q > 2^127` for BOTH `CDH` and `DDH` in Shoup/Maurer GGM (via general multivariate Schwartz–Zippel), AND proved `Square-CDH` (`x(k•G) ↦ x(k²•G)`) requires `RatArithCircuit.depth ≥ 249` (`deg > 2^248`) via pure `ring` Bézout coprimality (`A^7, B^7 ∈ (dblNum, dblDen)`) + `4d ≠ 16d` doubling-degree mismatch!

### Next Tractable Wave Leads
- **Lead A (`ProtocolBIP340.lean`):** True BIP-340 x-only Taproot EUF-CMA (`qS > 0` signing queries via `algRepVec_collapse_to_algRep`) + FPS20 ideal-conversion ECDSA. **DONE (`3.41s` on `mac`, `+ qH/n` adaptive BIP-340 + `≤ qS/n` abort + `≤ 2 qS qH / n` collision + `+ q/n` FPS20 uncommitted ECDSA with `z = 0` sharpness witness!).**
- **Lead B (`GateElimSharp.lean`):** Red'kin's sharp `4(n - 1)` `Cslib` `Parity` floor + Schnorr `3(n - 1)` binary-gate floor + concrete `secp256k1` depth push. **DONE (`4(n-1)` exact match to `parityDeMorganCircuit n`, `3(n-1)` binary, AND unconditional `3 ≤ C.depth` on concrete `secp256k1` `BoolCircuit 513 256`!).**
- **Lead C (`GLVGenericVise.lean`):** Order-6 GLV automorphism-aware generic vise (`√(n / 6)` speedup on `secp256k1`). **DONE (`1.210×` tight two-sided vise beating non-GLV `GenericFloor` by `> 2×` + global affine homomorphism `phiPoint : affCurve.Point →+ affCurve.Point`!).**
- **Lead D (`InnerProdAlgFloor.lean`):** Extend `RationalBitFloor` to all 256 key bits and all `2^256 - 1` Goldreich–Levin inner products. **DONE (ZERO exceptions across all 256 bits including negation-invariant bit `1` & MSB `255` at `depth ≥ 189`/`253`, and all `2^256 - 1` GL masks at `depth ≥ 188`/`252`!).**

---

## Phase 2 Wave 2 Field Notes: Sealing BIP-340 & Uncommitted ECDSA, Sharp `4(n-1)` + Concrete Depth `≥ 3`, `1.210×` GLV Vise, and All `2^256 - 1` GL Inner Products in Smooth Algebra (Dec 2026)

All four Phase 2 Wave 2 modules —
[`ProtocolBIP340.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ProtocolBIP340.lean) (1,924 LOC),
[`GateElimSharp.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/GateElimSharp.lean) (5,603 LOC),
[`GLVGenericVise.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/GLVGenericVise.lean) (1,948 LOC), and
[`InnerProdAlgFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/InnerProdAlgFloor.lean) (2,273 LOC) —
bring the repository to **33 Lean modules / ~46,100 LOC / 7,731 Lake jobs**, **0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only** (built and audited on Apple M4 Pro remote build host `mac`).

### Four Structural Insights + Strict False-Positive / False-Negative Gut-Check

1. **Top-Edge Bitcoin Signature Protocols Completely Closed (`ProtocolBIP340.lean`):**
   - Formalized Bitcoin's exact BIP-340 x-only Taproot verification (`evenYRep`, `liftX_unique`, cofactor `h = 1` coverage `liftX_covers_full_curve`, exact `2^{qS}`-to-`1` zero-knowledge transcript simulation with abort `≤ qS / n` and RO programming collision `≤ 2 qS qH / n`), proving the full adaptive `qS`-signing / `qH`-hash BIP-340 EUF-CMA AGM bound (`+ qH / n`, `< 2⁻¹²⁷` for `qH ≤ 2¹²⁸`).
   - Simultaneously proved the FPS20 (PKC 2020) reduction for standard **uncommitted** Legacy/SegWit Bitcoin ECDSA (`s·R = z·G + r·Q` with `z = H(m) ≠ 0` chosen before nonce queries): across both curve points `±R` sharing an `x`-coordinate, extraction failure forces the *same* unique bad conversion output `r = b z a⁻¹`, yielding `+ q / n` (`< 2⁻¹²⁷` for `q ≤ 2¹²⁸`), paired with an explicit `z = 0` trivial forgery witness (`ecdsa_zero_hash_trivial_forgery`).
   - **Lean engineering lesson:** Comparing `Fintype {x : ZMod n // x ≠ 0}` synthesized via `ZMod`'s `DecidableEq` against `Classical.propDecidable` triggered `isDefEq` WHNF unfolding of `List.finRange Secp256k1.n` (`~2^256`) and hung for >5 min; factoring polymorphic `Fintype` lemmas via `Subsingleton.elim` dropped compilation of the entire 1,924-line file to **3.41s**.
   - **Gut-check (honest scope):** FPS20 models the conversion map `R ↦ r` as an idealized random/bijective conversion oracle (not raw `x(R) mod n`, which remains open in provable security), and both reductions assume algebraic adversaries (inheriting `AlgebraicGroupModel`'s Jaeger–Mohan caveat).

2. **Exact Sharp Gate-Elimination Ceiling (`4(n-1)` & `3(n-1)`) + Concrete `secp256k1` Depth `≥ 3` (`GateElimSharp.lean`):**
   - Proved BOTH Schnorr's sharp binary-gate bound **`3 * (n - 1) ≤ binaryGateCount C`** (free `.not`) AND Red'kin's (1973) exact total-gate bound **`4 * (n - 1) ≤ C.size`** over `Cslib` `{AND, OR, NOT}`, matched identically by constructive `parityDeMorganCircuit n` (`size = 4(n-1)`, `binaryGateCount = 3(n-1)`), and pulled both back onto `m`-point `secp256k1` summation.
   - Achieved a direct unconditional breakthrough inside the Blank Center: pushed concrete single-point `secp256k1` `BoolCircuit 513 256` (`SolvesSecpExact C`) from `depth ≥ 2` (`CircuitFloor2`) to **`3 ≤ C.depth`** (`secp256k1_exact_depth_ge_three`) using a kernel-checked 79-point consecutive affine chain starting at `2^255 + 111`, `O(512 × 40)` bitmask pair-coverage certificates, and a complete 6-way depth-`≤ 1` affine wire classification.
   - **Gut-check (honest scope):** `4(m-1)` / `3(m-1)` apply to `m`-point summation (linear in `m`), while `3 ≤ C.depth` holds for exact single-point `SolvesSecpExact C`; concrete `depth ≥ 4` and `1/2`-approximate concrete depth remain open.

3. **Two-Sided GLV Order-6 Automorphism Vise Tightened to `1.210×` (`GLVGenericVise.lean`):**
   - Proved `(x, y) ↦ (β·x, y)` is a global affine group-law homomorphism `phiPoint : affCurve.Point →+ affCurve.Point` agreeing with `λ • P` on **all** of `Secp256k1.Subgroup`, and that `G₆ = {±1, ±λ, ±λ²}` partitions `(ZMod n) \ {0}` into `(n - 1) / 6` free orbits.
   - Sealed Bitcoin's GLV-equivariant generic query complexity within **`1.210×`**: lower bound `138,919,694,... > 2^126` vs constructive birthday upper bound `168,092,923,...` (`100 * upper ≤ 122 * lower`, using distinct-orbit `X`-coefficients + greedy shift double-counting + pure-`ℕ` quadratic product bound on `∏(n + 6k)`), **strictly piercing the identical-model non-GLV lower bound (`340,282,366,...`) by more than `2×`**!
   - **Gut-check (honest scope):** Matches the standard Maurer linear-combination GGM (identical model for both GLV and non-GLV comparison); the `1.681 × 10^38` upper bound is existential/non-uniform (proving a deterministic `q`-query tree exists, not `O(1)` memory like Pollard-rho).

4. **All 256 Key Bits (Closing `Bit 1`!) & All `2^256 - 1` Goldreich–Levin Inner Products Sealed in Smooth Algebra (`InnerProdAlgFloor.lean`):**
   - Unified `RationalHalfFloor`, `RationalBitFloor`, `PTFFloor`, and `GoldreichLevin`: pairing `k` (`k.testBit j = false`) with `k + 2^j` has zero carry out of bit `j`, avoids the shift pole `s = 2^j` automatically, and leaves at most `(2^256 - n) + 1 < 2^129 + 1` unpaired scalars for **every** `j : Fin 256` (even MSB `j = 255`!).
   - With sharp multiplicity-2 Riemann–Roch root counting (`6D` directional via `linShiftObs` for single bits, `12D` bidirectional via `sqShiftObs` for general inner products), **EVERY single private-key bit `j : Fin 256` — INCLUDING `PTFFloor`'s negation-invariant bit `1`! —** requires `deg > 2^188` / `RatArithCircuit.depth ≥ 189` / `mulDepth ≥ 189` at `1/2 + 2⁻⁶⁴` (`> 2^252` / `≥ 253` exact), and **EVERY nonzero Goldreich–Levin inner product `⟨k, r⟩ mod 2` (`2^256 - 1` masks)** requires `deg > 2^187` / `depth ≥ 188` / `mulDepth ≥ 188` at `1/2 + 2⁻⁶⁴` (`> 2^251` / `≥ 252` exact)!
   - **Gut-check (honest scope):** Completely seals smooth field algebra (`+`, `-`, `*`, `/` over `𝔽_p`, any two-value encoding `c₀ ≠ c₁`), leaving Boolean bit-extraction / unbounded-weight `TC⁰` thresholds as the sole non-generic frontier.

---

## Phase 2 Adversarial Audit (Gemini 4 Carbon) & Late-2026 Complexity Breakthrough Survey (Dec 2026)

### 1. Independent Carbon Audit Verdict (`e31ba32`, all 8 Phase 2 modules, 20,097 LOC)
- **0 critical bugs found:** Zero vacuous hypotheses, zero bit-index/endianness/wrap-around mismatches, zero `.const`-gate cheats, zero banned primitives (`sorry`, `admit`, `native_decide`, `unsafe`, `extern`), and all **63 `#print axioms` checks** verified exclusively on `{propext, Classical.choice, Quot.sound}` on `mac` (`7,731` Lake jobs, `0` warnings).
- **Precision & docstring remediations applied immediately:**
  1. `ProtocolBIP340.lean`: clarified upfront static `qS` transcripts + adaptive `qH` hashes (with standalone ZK simulation bounds) for BIP-340, and UF-KOA (`qS = 0`) single pre-committed `z ≠ 0` + i.i.d. uniform idealized conversion oracle for ECDSA.
  2. `PTFFloor.lean`: clarified the `j = 1` positive witness (`secp256k1_bit1_computable_by_x_only_ptf`) is a high-degree `x`-only lookup function (exact dichotomy for separable arbitrary-degree PTFs, leaving `bit 1 ∉ TC⁰_depth1` (`LTF`) open).
  3. `GLVGenericVise.lean`: clarified everywhere that the `1.681 × 10^38` birthday upper bound is **existential / non-uniform** (matching `NOTES.md`).
  4. `GoldreichLevin.lean` / `GateElimSharp.lean` / `RationalBitFloor.lean` / `CDHFloor.lean`: documented fixed-`x` (`r`-only) advantage in `GoldreichLevin`, `Cslib` `.not`-counting depth in `GateElimSharp`, fixed `(Zero Axioms)` → `(Standard Axioms Only)` in `RationalBitFloor.lean:16`, and fixed `248 ≤ C.depth` → `249 ≤ C.depth` in `CDHFloor.lean:76`.

### 2. Strategic Impact of Late-2026 OpenAI & Anthropic Breakthroughs (Pending Full Human Peer Review)
- **OpenAI *"The Exponential Time Hypothesis is False"* (Oct 26, 2026) + Zhejiang Univ. ePrint `2026/3020` (Liu–Zhang–Ren, Nov 2026):** Claimed deterministic $2^{O(b/\sqrt{\log\log b})} = p^{o(1)}$ algorithm for prime-field DLP and prime-order elliptic curves via OpenAI's Boolean tensor contractions. **Zero practical impact on 256-bit `secp256k1`** (galactic crossover at tens of thousands of bits), **BUT** asymptotically threatens `AsymptoticExpECDLP` / `AsymptoticRhoFloor` (`2^{ℓ/2}`) while leaving **`AsymptoticSuperpolyECDLP` (`ECDLP ∉ P/poly`)** and concrete 256-bit bounds completely intact!
- **Anthropic (`anthropics/formal-math/vp-vnp`, Nov 23, ~73k LOC Lean 4 + `nanoda`) & OpenAI (`openai/math` Family 379, Nov 24):** Claimed `VP ≠ VNP` over every field (Euclidean tensor prices / border complexity) — strictly algebraic, does not settle Boolean `P vs NP`. Also established independent second-kernel verification (`nanoda` / `lean4lean`) as the gold standard for large Lean 4 proof repos.
- **OpenAI *"The matrix multiplication exponent is nine fourths"* ($\omega = 9/4$, Nov 24) & Wu–Wang (`arXiv:2611.02560`, Nov 2026):** Intermediate Theorem 2.2 yields the first claimed unconditional superlinear Boolean circuit lower bound (`n (log n)^σ` for Element Distinctness), and `arXiv:2611.02560` extends Williams' subexponential `#SAT`/CNF-counting-to-lower-bounds engine to unbounded `AND/OR` + `XOR` / symmetric gates ($\Omega(m \sqrt{\log m})$).

### 3. Wave 3 Selection (Directly Shaped by Carbon + Late-2026 Breakthroughs!) — COMPLETED!
1. **Asymptotic Target Hardening & Algorithmic Method (`SubexpCountingBridge.lean`):** **DONE** (`AsymptoticSuperpolyECDLP`, `AsymptoticSubexpECDLP`, `subexp_algorithm_refutes_asymptoticExpECDLP`, plus genuine `Cslib` `universalTruthTableGen` + exact/approximate `#SAT → Avoid` explicit lower bounds + `avoid_is_target_agnostic` guardrail).
2. **`RhoFloor/PTFBit1AndDepth2.lean`:** **DONE** (pseudo-Mersenne collapse of `Secp256k1.p` + 269-pair kernel-checked Farkas certificate seals **ALL 256/256 private-key bits `∉ TC⁰_depth1`** on compressed & uncompressed keys, PLUS first unconditional breach into **depth-2 `TC⁰`**: all 16 Boolean combiners of any 2 `LTF`s refuted, `TC0Circuit 257 2` `size ≥ 4`, `OR_m ∘ LTF` / `AND_m ∘ LTF` `m ≥ 4`!).
3. **`RhoFloor/GLVAIGenericVise.lean`:** **DONE** (`G₆`-equivariant `GLVEquiv` model + cyclic quotient isomorphism `GLVOrbit ≃ ZMod ((n - 1) / 6)` seals the final Generic/Preprocessing corner: `> 2^80` vs `8.47 × 10²⁵` at `Pr ≥ 1/129` beating plain `CircuitCeilings` by `> 6^{1/3}`, `> 2^82` at `1/2`, plus constructive 100%-win zero-advice GLV-BSGS in `< 2^128` queries!).
4. **`RhoFloor/MultiSigTaproot.lean`:** **DONE** (standalone composed BIP-340 ZK-AGM extractor `+ (qH + qS) / n < 2⁻¹²⁶` closing Carbon Finding #1, naive rogue-key cancellation witness, honest two-round `MuSig2` completeness, `BIP-327` `SecondKey` immunity in both orderings, and tight key-only `KeyAgg` AGM security `+ (qAgg + qH) / n < 2⁻¹²⁶`).

---

## Phase 2 Wave 3 Field Notes: Sealing All 256/256 Bits `∉ TC⁰_1` + Depth-2 `TC⁰` Breach, Completing the Entire Generic/GLV/Preprocessing Continent, Post-ETH `#SAT → Avoid`, and Taproot `MuSig2` (Dec 2026)

All four Phase 2 Wave 3 modules —
[`SubexpCountingBridge.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/SubexpCountingBridge.lean) (2,318 LOC),
[`PTFBit1AndDepth2.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/PTFBit1AndDepth2.lean) (3,491 LOC),
[`GLVAIGenericVise.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/GLVAIGenericVise.lean) (2,388 LOC), and
[`MultiSigTaproot.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/MultiSigTaproot.lean) (1,444 LOC) —
bring the repository to **37 Lean submodules (38 files) / 55,778 LOC / 7,739 Lake jobs**, **0 `sorry`, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** (built and audited on `mac`).

### Four Structural Discoveries & Strict Honest-Scope Gut-Check

1. **Pseudo-Mersenne Compression Closes Bit 1 & Crosses Into Depth-2 `TC⁰` (`PTFBit1AndDepth2.lean`):**
   - **Discovery:** Because Bitcoin's prime `p = (2^223 - 1) · 2^33 + (2^32 - 977)` is pseudo-Mersenne, pairing `s` and `n - s` for points with `y % 2^33 ≤ 2^32 - 977` identically cancels `y`-bit `32` and makes all 223 high `y`-bits exact complements — shrinking a 513-bit Farkas check to 269 pairs (`538` points) and killing **bit `1` in depth-1 `TC⁰` (`LTF`) on both compressed and uncompressed keys** (sealing **256 / 256 bits**!).
   - **Depth-2 `TC⁰` breach:** Embedding `XOR₂`/`XNOR₂` of two `LTF`s as degree-2 `PTF`s `±(2·s₁ + 1)(2·s₂ + 1)` + sign-splitting `OR_m`/`AND_m` on `T_±` vs `F_±` killed **all 16 Boolean combiners of any 2 unbounded-weight `LTF`s**, forcing **`4 ≤ C.size`** on every `TC0Circuit 257 2` and **`m ≥ 4`** hidden gates on every `OR_m ∘ LTF` / `AND_m ∘ LTF`.
   - **Honest scope:** Depth-2 `TC⁰` with `≥ 3` hidden threshold gates (e.g., `MAJ_3 ∘ LTF` or polynomial fan-in `TC⁰` depth 2) remains open.

2. **The Entire Generic / GLV / Preprocessing Continent Is Now 100% Sealed (`GLVAIGenericVise.lean`):**
   - **Discovery:** Using the cyclic quotient isomorphism `GLVOrbit ≃ ZMod ((n - 1) / 6)`, BOTH chain-merge preprocessing AND zero-advice BSGS lift existentially (non-uniformly, via `Classical.choose`) into the exact same `GLVAIGenericAdversary` model — proving Bitcoin's balanced `S = T` GLV preprocessing vise (`> 2^80` vs `8.47 × 10²⁵` at `Pr ≥ 1/129`, strictly beating plain `CircuitCeilings` by `> 6^{1/3}`) AND giving a **100%-win GLV-BSGS** in `< 2^128` queries (`2.78 × 10³⁸`, strictly below `GenericFloor`'s `1/2`-win non-GLV floor!).
   - **Honest scope:** Applies to the labeled `GLVAIGenericAdversary` (RAM/oracle preprocessing) model, distinct from combinational single-instance `BoolCircuit` size.

3. **Post-ETH Resilience + Explicit `#SAT → Avoid` Engine (`SubexpCountingBridge.lean`):**
   - Formalized `AsymptoticSuperpolyECDLP` & `AsymptoticSubexpECDLP` so the bridge to `ECDLPBit ∉ P/poly` survives even if a `2^√ℓ` / `p^{o(1)}` subexponential solver refutes `AsymptoticExpECDLP`.
   - Synthesized a genuine `Cslib` `universalTruthTableGen` circuit and proved exact + approximate `#SAT` `(m + 1)`-query `OracleTree` algorithms (with abstract `SatCountAlgo.cost`) deterministically build `explicitHardFamily A ∉ P/poly` (`> 2^ℓ / (4ℓ)` gates) — paired with the explicit honesty theorem `avoid_is_target_agnostic` showing why `#SAT → Avoid` produces a hard function in `E^{#SAT}` rather than targeting Bitcoin's fixed `ECDLPBitFunc` without an additional `PolyReducesToECDLPBit` reduction.

4. **Taproot Multi-Party Signatures (`MuSig2` / `BIP-327`) & Composed BIP-340 ZK-AGM (`MultiSigTaproot.lean`):**
   - Composed `ProtocolBIP340`'s ZK simulator and AGM extractor into one standalone `bip340StandaloneExtractor` (`+ (qH + qS) / n < 2⁻¹²⁶`), answering Carbon Finding #1 directly.
   - Proved naive multi-sig rogue-key cancellation (`P₂ = x₂·G - P₁`), honest two-round `MuSig2` completeness (identical on-chain to single-key BIP-340), `BIP-327` `SecondKey` immunity in both 2-of-2 orderings (standalone lemmas), and tight key-only adaptive `KeyAgg` AGM security (`+ (qAgg + qH) / n < 2⁻¹²⁶`, modeling hashed honest slot `0` on distinct key-lists).
   - **Honest scope:** `MuSig2` AGM proof is key-only (`qS = 0`) adaptive `KeyAgg` + BIP-340 hash security; concurrent multi-session interactive signing security against ROS attacks additionally requires two-nonce binding + AOMDL.


---

## Phase 2 Wave 4 Field Notes: All 256 Outputs Depth `≥ 3` & `size ≥ 392`, Algebraic Proof Complexity (`NS`/`PC` `2^256` Size & `2^252` `secp256k1` Cert Floors), Degree-3 `PTF` Breach + `≥ 5` Multi-Error Depth-2 `TC⁰` + `MAJ_3` Obstruction, and `BIP-341` / `FROST` (Dec 2026)

All four Phase 2 Wave 4 modules —
[`ConcreteCircuitPush.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ConcreteCircuitPush.lean) (2,174 LOC),
[`ProofComplexityFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ProofComplexityFloor.lean) (2,783 LOC),
[`TaprootTweakAndFrost.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/TaprootTweakAndFrost.lean) (1,678 LOC), and
[`PTFDepth2AndDeg3.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/PTFDepth2AndDeg3.lean) (8,705 LOC) —
bring the repository to **41 Lean submodules (42 files) / ~71.1k LOC / 7,749 Lake jobs**, **0 `sorry`, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** (built and audited on `mac`).

### Four Structural Discoveries & Strict Honest-Scope Gut-Check

1. **Concrete `BoolCircuit 513 256` Pushed to Depth `≥ 3` on ALL 256 Outputs & `size ≥ 392` (`ConcreteCircuitPush.lean`):**
   - **Discovery:** Replacing consecutive `+G` steps with a **120-point pure affine-doubling chain** (`P_{t+1} = 2 • P_t`) + `131,072`-bit GMP outer-product coverage certificates simultaneously hit every output bit `j : Fin 256`, proving **`3 ≤ C.outputDepths j`** across **all 256 outputs** (counting unary `.not` as `+1` depth per `Cslib`)! Combining sharp 256-bit non-infinity coordinate support with `|D₂|² + |D₂| ≥ 256` forced `16 ≤ |D₂|` internal depth-`≥ 2` gates, lifting our unconditional concrete `secp256k1` gate floor from `384` to **`392 ≤ C.size`** (`784 + unary + pure ≤ 2 * C.size`).
   - **Honest scope:** Completely loophole-free over unrestricted classical De Morgan silicon (`SolvesSecpExact C`), yet in CPU time `392` gates / depth `≥ 3` is still `< 1` nanosecond — highlighting why breaking past linear gate elimination requires brand-new 2026 tools.

2. **Algebraic Proof Complexity (`Nullstellensatz` & `Polynomial Calculus`) Sealed Over `𝔽_p` (`ProofComplexityFloor.lean`):**
   - **Discovery:** Formalized `NSProof`, `PCProof`, `ns_to_pc`, and the full Impagliazzo–Pudlák–Sgall (1999) greedy hitting-set size-degree tradeoff over any field `K`. Proved exact `SL₂` Boolean-lattice Hard Lefschetz (`D ∘ U - U ∘ D = (|α| - 2r) • I`) + falling-factorial pseudo-expectation giving unconditional **`2 ^ (m / 6) ≤ pf.monomialSize`** (**`2 ^ 256`** on the standalone 1,536-variable knapsack instance) over `ZMod Secp256k1.p`, and instantiated exponential `NSProof`-only algebraic bit/GL certification floors directly on `secp256k1` (`> 2^252` exact / `> 2^188` at `1/2 + 2⁻⁶⁴` across all 256 bits, `> 2^251` / `> 2^187` across all `2^256 - 1` GL masks) plus Rabinowitsch `PC`/`NS` curve-equation dlog refutation floors (`> 2^251`, embedding `P(X, Y)` inside axiom 3).
   - **Honest scope:** Rules out direct algebraic `NS` bit/GL certification and `P(X,Y)`-axiom Rabinowitsch `PC`/`NS` over `𝔽_p`, not bit-blasted auxiliary-variable `NS`/`PC` of scalar multiplication or propositional `Resolution` / `Frege`.

3. **First Breach Into Degree-3 `PTF`s, Support `≥ 4`, `≥ 5` Multi-Error Depth-2 `TC⁰` & `MAJ_3 ∘ LTF` (`PTFDepth2AndDeg3.lean`):**
   - **Discovery:** Using a 750-point GLV chain (`2,250` distinct curve points) and branchless 16-bit radix-packed `by decide +kernel` Farkas verifiers, proved: (a) unrestricted-degree `y_par`-interaction support **`≥ 4`** (`≥ 5` total compressed bits), (b) **first unconditional breach into degree-3 `PTF`s** (all 513 cyclic adjacent-quadratic features across all 256 `x`-bits AND the full 24-bit dense cubic window `x_0..x_23`, with arbitrary-degree `P₀(x)` in the window theorems and `totalDegree ≤ 3` in the total-degree corollary), (c) via 5 GLV-disjoint Farkas blocks, **`≥ 5` errors** across all `33,154` degree-2 `PTF` monomials, `OR_3`/`AND_3 ∘ LTF`, all 16 binary combiners of 2 `LTF`s, and `TC0Circuit 257 2` (`size ≤ 3`), and (d) exact **`MAJ_3 ∘ LTF`** sign-opposition, `≥ 5` seam errors, and parallel-hyperplane slab collapse when a gate is `x`-only!
   - **Honest scope:** Full unrestricted degree-3 `PTF` over all $\binom{257}{3} \approx 2.8\text{M}$ monomials and unrestricted `MAJ_3 ∘ LTF` with all three `w_y ≠ 0` remain open; pushing to general degree `d` via OpenAI's `GotsmanLinial` ($I(f) \le 8 d \sqrt{n}$) is our top Wave 5 attack!

4. **Bitcoin Taproot Protocol Rim Complete (`TaprootTweakAndFrost.lean`) — Pivot to 100% Core Hardness:**
   - Completed `BIP-341` TapTweak (exact completeness, unhashed-tweak forgery witnesses, tight key-only `qS = 0` / zero-`qT`-loss `+ qH / n < 2⁻¹²⁷` AGM reduction) and `RFC 9591` **`FROST`** `t`-of-`m` threshold Schnorr (`1 ≤ t ≤ m`: Shamir Lagrange + `(t - 1)`-privacy bijection, Feldman VSS, on-chain BIP-340 completeness, exponent-simulated VSS, tight key-only `qS = 0` `(t - 1)`-corruption `+ qH / n < 2⁻¹²⁷` AGM bound).
   - **Strategic pivot confirmed:** Stop adding Bitcoin protocol side-quests here. Wave 5+ mines the newly cloned **`openai/math`** and **`anthropics/formal-math`** late-2026 Lean 4 proof engines (`GotsmanLinial`, `DepthThree` signed-CNF restriction, bit-tensor networks & `Ov.Duality` gauges, and `eth/CircuitLowerBound`) strictly to shrink the core `secp256k1` computational hardness map from the edges.

---

## Carbon Waves 3–4 Audit & Phase 2 Wave 5 Field Notes: Unrestricted-Degree `PTF` Sensitivity (Gotsman–Linial), Håstad-Free Signed-CNF Depth-3, `Cslib → TrivalentBitNet` + `Ov.Duality` Gauges, and 32-Bit Cubic `PTF` / Hypercube Extreme-Point Discovery (Dec 2026)

### 1. Independent Gemini 4 Carbon Adversarial Audit Verdict (Waves 3–4, Commit `da71175`)
- **Verdict:** **0 critical bugs**, **0 vacuous hypotheses**, **0 banned tokens**, and **331 / 331** public theorems across all 8 Waves 3–4 modules verified on `mac` strictly on `[propext, Classical.choice, Quot.sound]` (confirming `by decide +kernel` adds zero compiler axioms and every radix-packed certificate bridge is sound end-to-end).
- **All 6 scope-precision doc fixes + nits applied across `.lean` files, `RhoFloor.lean`, `README.md`, `MAP.md`, and `NOTES.md`:**
  1. `ProofComplexityFloor`: Part 4 bit/GL certifiers are `NSProof`-only; Rabinowitsch embeds `P(X,Y)` in axiom 3; Part 3's `2^256` `monomialSize` is the standalone 1,536-var knapsack instance.
  2. `TaprootTweakAndFrost`: Explicit `qS = 0` (`UF-KOA`, key-only) labels + `1 ≤ t ≤ m` inhabitance note.
  3. `GLVAIGenericVise`: Changed "constructive" upper-bound wording to **existential / non-uniform** (via `Classical.choose` in `glvOrbitEquivZMod` / `chainMergeAdversary`).
  4. `MultiSigTaproot` / `SubexpCountingBridge` / `ConcreteCircuitPush` / `PTFDepth2AndDeg3`: Documented slot-`0` `KeyAgg` distinct key-lists, abstract `SatCountAlgo.cost` / `(m + 1)`-query `OracleTree`, `Cslib` `.not`-counting depth, and `totalDegree ≤ 3` vs. arbitrary `P₀(x)` in `low24_totalDegree`, plus fixed `8,701 → 8,705` LOC above.

### 2. Phase 2 Wave 5 — 100% Pure Hardness (4 New Modules, +20,487 LOC → 45 Submodules / 46 Files, ~91.7k LOC)
All four Phase 2 Wave 5 modules —
[`PTFSensitivityFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/PTFSensitivityFloor.lean) (2,962 LOC, 4.79s on `mac`),
[`Depth3SignedCNF.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Depth3SignedCNF.lean) (4,736 LOC, 7.35s on `mac`),
[`BitTensorGauge.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/BitTensorGauge.lean) (2,726 LOC, 6.07s on `mac`), and
[`MAJ3SlabPush.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/MAJ3SlabPush.lean) (10,063 LOC, 25.50s on `mac`) —
compile with **0 errors, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** on `mac`.

#### Four Major Breakthroughs & Honest-Scope Gut-Checks

1. **Exact Gotsman–Linial PTF Sensitivity & DRST Noise Sensitivity (`PTFSensitivityFloor.lean`, ported from `openai/math`):**
   - **Discovery:** Ported OpenAI's Sept 25, 2026 finite-dimensional weighted orthogonal Fourier grading + tridiagonal commutator + binomial block coupling proof of **`I(f) ≤ 8 d √n`** (`ptf_averageSensitivity_le_eight_mul_deg_sqrt`), generalized directly to non-multilinear real polynomials and bridged onto `PTFFloor.evalPTF` (`evalPTF_averageSensitivity_le_eight_mul_deg_sqrt`), PLUS the full DRST random-bucketing & Parseval-monotonicity proof of Boolean Noise Sensitivity **`NS_η(f) ≤ 8√2 d √η`** (`evalPTF_noiseSensitivity_le`).
   - **Payoff:** Unconditional **unrestricted-degree `d = Ω(√n)`** PTF floors for `Parity` and multi-point `secp256k1` summation (`secp256k1_iterAdd_dlog_lsb_ptf_degree_ge_sqrt_div_eight`, `secp256k1_compressed_iterAdd_dlog_lsb_ptf_degree_ge_sqrt_div_eight`), general high-sensitivity curve predicates (`valid_edge_sensitive_ptf_degree_floor`), AND concrete `secp256k1` `y`-sign coordinate influence `> 0.499999` (`secp256k1_sign_bit_influence_gt`).
   - **Honest scope:** On concrete 257-bit single-point `secp256k1`, total valid-point sensitivity `I(f)` needs lower bounds on `x`-bit influences across sparse valid-key flips (whereas flipping bit `256` alone gives `Inf_{256} > 0.499999`, which bounds `I ≥ 0.5`). Multi-point summation already crosses `d ≥ √m / 8` unconditionally for all `m`!

2. **Håstad-Free Signed-CNF Random Restriction Engine (`Depth3SignedCNF.lean`, ported from `openai/math`):**
   - **Discovery:** Ported OpenAI's Sept 23, 2026 elementary path-expansion proof of `signed_cnf_restriction_lemma` (`|E[G · H_{T,ρ}]| ≤ W · corr_b(G)` with `E[W] ≤ (1 - θ)⁻¹`, completely independent of the number of clauses — **ZERO Håstad Switching Lemma!**) and master depth-3 `OR-AND-OR` circuit engine (`Circuit3.acceptance_density_le`, `depth3_super_sqrt_barrier_break` beating `2^{Ω(√n)}`).
   - **Payoff:** Unconditional exponential depth-3 floors **`2^(√n / 24) < C.gateCount`** for `Parity` and multi-point `secp256k1` summation (`secp256k1_iterAdd_depth3_signedCNF_lower`), plus concrete masked `secp256k1` depth-3 transfer (`secp256k1_depth3_lower_of_restricted_cnf_corr_explicit`, valid-odd density `≥ 127/512`).
   - **Honest scope:** Unconditional concrete single-point `secp256k1` depth-3 exponential floors still need a concrete small-width CNF correlation bound `corr_b(secp256k1MaskedSign) ≤ ε` over `257`-bit restrictions — now reduced cleanly to one sharp analytic inequality!

3. **Exact `Cslib → TrivalentBitNet` Compiler Over `𝔽₂` & `𝔽_p` + `Ov.Duality` Gauges + Batch Key-Distinctness (`BitTensorGauge.lean`, ported from `openai/math` + `anthropics/formal-math`):**
   - **Discovery:** Built an exact trivalent bit-tensor network model (`TrivalentBitNet K`) and compiled **every `Cslib` `BoolCircuit n m`** linearly (`netVolume ≤ 9 * (n + m + C.size)`, exact indicator semantics `boolCircuit_to_trivalentBitNet_sound`) over ANY `CommRing K` — instantiated directly on `ZMod 2` AND Bitcoin's `ZMod Secp256k1.p`! Ported Anthropic's `vp-vnp/Ov/Duality/Abstract.lean` monoidal tensor-cover gauges (`Cover`, `IsPre`, `Keeps`, `IsPre.rad`), proved metric wire-contraction & uniform-demand routing floors (`r * Δ ≤ m`), proved the characteristic-free `Tag(h, h)` → two-call `D_w` identity, and pulled back batch `secp256k1` public-key distinctness (`w ≤ 120`: valid-subgroup domain for `secp256k1_batch_pubkey_distinctness_embeds_Dw` vs. all-257-bit bitstring domain for zero-padded `secp256k1_bitstring_distinctness_to_Dw_trivalentNet`, restricting with at most `+1` gate via `boolCircuit_substPosConst`).
   - **Honest scope:** Establishes the exact algebraic/tensor-network bridge from raw `Cslib` Boolean circuits into late-2026 tensor-price & routing frameworks; Wave 6 connects `Ov.Duality` directly to matrix-rank covers & wire min-cut bounds over `𝔽_p` (`ArithmeticVPFloor`).

4. **32-Bit Low-Word Dense Cubic `PTF` Kill, `|w_2|, |w_3| ≥ 2` & Hypercube Extreme-Point Discovery (`MAJ3SlabPush.lean`):**
   - **Discovery #1 (Concrete push):** Using a shared `900`-point GLV chain (`2,700` curve points), pushed dense cubic `PTF` impossibility from 24 bits to the **entire 32-bit low word `x_0..x_31`** (`529` quadratic features on `y_par` + arbitrary `P₀(x)`), killed low-32 parallel slabs & `MAJ_3`/`TH_3` with low-32 active gate, proved **`≥ 5` errors** across the 24-bit cubic window (`3,020` GLV-disjoint keys), proved **`≥ 5` errors** across ALL 256 bits for every affine hyperplane & unit `|w_y| = 1` (forcing **`|w_2 256| ≥ 2 ∧ |w_3 256| ≥ 2`**), and proved exact all-256-bit `MAJ_3 ∘ LTF` `XNOR₂` quadrant & strict two-cone geometry (`≥ 123` agree & `≥ 123` disagree).
   - **Discovery #2 (Honest meta-obstruction):** Proved **`hypercube_vertex_not_in_convex_hull`** — NO vertex of `{0,1}^d` can EVER lie in the convex hull of other vertices! This formally explains why a naive 1-point convex-hull containment certificate can *never* kill unrestricted 256-bit parallel slabs, and **`parallel_slab_deg2_lagrangian_collapse`** proves any degree-2 Lagrangian/SDP relaxation on `{0,1}^256` must simultaneously balance all `32,897` quadratic moments. That tells us mathematically *why* killing unrestricted 256-bit `MAJ_3 ∘ LTF` requires higher-order convex/spectral structure rather than naive point-in-hull Farkas!

---

## Carbon Wave 5 Audit & Phase 2 Wave 6 Field Notes: Crossing 100k LOC — `Ω(m²)` Boolean Formulas, Border Complexity & Cut-Rank on `𝔽_p`, Exponential Depth-5 Algebraic Size + `SPD` Engine, and `Ω(√n)` Unrestricted Depth-2 `TC⁰` Width (Dec 2026)

### 1. Independent Gemini 4 Carbon Adversarial Audit Verdict (Wave 5, Commit `319113b`)
- **Verdict:** **PASS — 0 critical bugs, 0 major bugs, 0 banned tokens.** All **421 / 421** public theorem constants (**1,761 / 1,761** total `.thmInfo` constants) across all 4 Wave 5 modules verified strictly on `[propext, Classical.choice, Quot.sound]` on `mac`.
- **All 4 non-blocking docstring / summary polishes applied:** fixed `BitTensorGauge.lean:60` (`zero extra gates` → `at most +1 gate`), explicitly marked `secp256k1_depth3_lower_of_restricted_cnf_corr_explicit` and `depth3_super_sqrt_barrier_break`'s `b = Θ(n^{2γ})` correlation regime as conditional in `RhoFloor.lean`/`README.md`/`MAP.md`, and kept the valid-subgroup vs. all-257-bit bitstring domain distinction explicit on `BitTensorGauge`.

### 2. Phase 2 Wave 6 — 100% Pure Hardness (4 New Modules, +8,607 LOC → 49 Submodules / 50 Files, ~100.3k LOC!)
All four Phase 2 Wave 6 modules —
[`FormulaHittingFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/FormulaHittingFloor.lean) (1,350 LOC, 3.09s on `mac`),
[`ArithmeticVPFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ArithmeticVPFloor.lean) (1,565 LOC, 3.52s on `mac`),
[`Depth5ArithFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Depth5ArithFloor.lean) (1,328 LOC, 3.39s on `mac`), and
[`MAJ3SpectralPush.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/MAJ3SpectralPush.lean) (4,364 LOC, 7.44s on `mac`) —
compile with **0 errors, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** on `mac`.

#### Four Major Breakthroughs & Honest-Scope Gut-Checks

1. **First Unconditional Quadratic `Ω(m²)` Boolean Lower Bound on `secp256k1` (`FormulaHittingFloor.lean`):**
   - **Discovery:** Proved Khrapchenko's exact Hamming-edge theorem (`(E(A, B).card)² ≤ A.card * B.card * φ.leafSize`) on `DeMorganFormula n` (compiled linearly into `Cslib` `BoolCircuit n 1` in `≤ 2 * leafSize + 1` gates), giving **`n² ≤ φ.leafSize`** on `Parity n` and pulling back to **`m² ≤ φ.leafSize`** on `m`-point `secp256k1` summation (`secp256k1_iterAdd_dlog_lsb_formula_quadratic`, `secp256k1_compressed_iterAdd_dlog_lsb_formula_quadratic`) — breaking past the linear barrier unconditionally in the Boolean formula model!
   - Also proved Nečiporuk's integer subfunction-counting lower bound, concrete single-point `secp256k1` formula bounds (**`768 ≤ ∑ j, (φ j).leafSize`** across all 256 outputs, each compiled `Cslib` depth `≥ 3` counting `.not` as `+1`), and ported non-commutative arithmetic formula hitting (`NCFormula`, `word_matrix_hitting_family` of matrix dimension `d + 1` over `ℚ` and `ZMod Secp256k1.p`, with `Θ(n^d)` word-indexed tests in `wordsUpTo`).
   - **Honest scope:** Quadratic `m²` holds for fan-out-1 Boolean *formulas* (trees) on multi-point sums; general fan-out-arbitrary DAG circuits (`BoolCircuit`) still sit at linear `4(m - 1)` gates (`GateElimSharp`), and single-point `secp256k1` exact formulas are bounded at `768` leaves.

2. **Border Complexity (`LaurentSeries`), Exact Algebraic Circuit SIZE, Ryser & `TrivalentBitNet` Min-Cut on `𝔽_p` (`ArithmeticVPFloor.lean`):**
   - **Discovery:** Formalized Valiant algebraic circuits and **border complexity (`Approximates` over `LaurentSeries (ZMod Secp256k1.p)`)**, proving border-degree invariance (`border_degree_le_pow_size`) and immediately upgrading our `AlgebraicFloor` / `InnerProdAlgFloor` depth floors straight into **unconditional exact & border multiplication-gate SIZE floors** (`≥ 253` exact / `≥ 189` at `1/2 + 2⁻⁶⁴` across all 256 key bits; `≥ 252` / `≥ 188` across all `2^256 - 1` GL masks)!
   - Proved Ryser's exact permanent formula (`perm_eq_ryser`), exact `Nat.choose (2 * k) k` permanent row-cut rank & exact/border separated-product floors on `ZMod Secp256k1.p`, wired matrix rank into `BitTensorGauge.Ov.Duality` (`rank_isPre`, `rank_radius`), and proved **`trivalentBitNet_cut_rank_le_two_pow` / `bitcoin_boolCircuit_cut_floor`** (`log₂(cutRank) ≤ minCut` for every admissible internal-wire cut `(wireCutCosts N e).Nonempty`)!
   - **Honest scope:** Multiplication-gate size `≥ 253` / `≥ 189` comes from degree doubling (`2^s`); beating `log₂(deg)` to super-polynomial size on low-degree polynomials requires full border-rank / `vp-vnp` tensor-price amplification (demonstrated here for separated-product permanent sums at `C(2k, k)`).

3. **Unconditional Exponential Depth-5 Algebraic SIZE (`> 2^126` Exact, `> 2^93` Biased) & `SPD` Engine (`Depth5ArithFloor.lean`):**
   - **Discovery:** Formalized homogeneous & affine depth-5 (`ΣΠΣΠΣ`) algebraic circuits and arbitrary constant depth `2k + 1` over Bitcoin's `𝔽_p`, proving **unconditional exponential SIZE** floors directly on `secp256k1` (**`> 2^126`** exact, **`> 2^93`** at `1/2 + 2⁻⁶⁴` bias across all 256 key bits & nonzero GL masks, with `totalSize` charging gates + wires with product fan-in multiplicity)!
   - Built a complete **Shifted-Partial Derivative (`SPD`)** rank engine over arbitrary fields (`spdDim_add_le`, `spdDim_prod_linear_le`, `spdDim_depth3_le`, `spdDim_depth4_le`, `spdDim_depth4_arity_le`), explicitly caught and proved the `P = X²` (`d = 1, k = 2`) counterexample to naive `C(d, k)` for nonlinear factors when `k > d` (`secp256k1_quadratic_spd_pos`), and proved explicit **`2^b`** top-summand depth-3 and depth-4 floors over `ZMod Secp256k1.p`!
   - **Honest scope:** Depth-5 exponential `> 2^126` / `> 2^93` size holds for bounded-depth `ΣΠΣΠΣ` algebraic circuits over `𝔽_p` (not unrestricted-depth Boolean circuits).

4. **`Ω(√m)` Unrestricted Depth-2 `TC⁰` Width, Dimension-Free Fourier Tails, Curve-Membership Sensitivity (`≥ 152`) & Zero-`x`-Only `MAJ_3` Kill (`MAJ3SpectralPush.lean`):**
   - **Discovery:** Directly answered Wave 5's `hypercube_vertex_not_in_convex_hull` wall! Proved union-bound sensitivity & noise-sensitivity ceilings for **ANY Boolean combiner `g(L_1, ..., L_k)`** of unbounded-weight `LTF`s (including `TC0Circuit n 2` and `MAJ_k ∘ LTF`), giving unconditional **`√m / 8 ≤ k`** hidden threshold gates for `Parity` and `m`-point `secp256k1` summation (killing `MAJ_3 ∘ LTF` for all `577 ≤ m < n`), plus dimension-free Fourier tails **`≤ 32 k d / √t`** bridged onto `GoldreichLevin`!
   - On concrete 256-bit `secp256k1`: proved curve-membership `isValidSecpX` (`y² = x³ + 7 (mod p)`) is sensitive on **all 256 `x`-bits** with concrete **point sensitivity `≥ 152` at `x = 1985`** and **`isValidSecpX ∉ TC⁰_depth1`**, AND via kernel-verified `GF(2)` 2-adic descent proved **all-256-bit `MAJ_3`/`TH_3 ∘ LTF` unit-`y_par` impossibility (`|w_j 256| ≤ 1` & opposing `(+1, -1)` forbidden) with ZERO `x`-only gate assumption**!
   - **Honest scope:** `Ω(√m)` depth-2 `TC⁰` width applies to multi-point sums (`m ≥ 577` for `MAJ_3`); single-key `MAJ_3 ∘ LTF` remains open when the lone-sign gate has `|w_lone 256| ≥ 2` (or collapses to `±y_par` with both opposing gates `|w_j 256| ≥ 2`).

---

## Carbon Wave 6 Audit & Phase 2 Wave 7 Field Notes: Communication & Karchmer–Wigderson Depth, Quadratic Unrestricted DAG Branching Programs, Razborov Exponential Monotone `k`-Clique + Berkowitz Slice Isolation, and All-8.99-Billion-Monomial Degree-5 `PTF` Kill on `isValidSecpX` (Dec 2026)

### 1. Independent Gemini 4 Carbon Adversarial Audit Verdict (Wave 6, Commit `c45f86d`)
- **Verdict:** **PASS — 0 critical bugs, 0 major bugs, 0 banned tokens.** All **933 / 933** compiled `.thmInfo` constants (**504 / 504** public) across all 4 Wave 6 modules verified strictly on `[propext, Classical.choice, Quot.sound]` on `mac` (6 for 6 clean Carbon audits across Waves 1–6!).
- **All 5 non-blocking doc / summary polishes applied:** added top module header & `Θ(n^d)` word-family cardinality note to `FormulaHittingFloor.lean` + summaries, qualified `bitcoin_boolCircuit_cut_floor` with admissible internal-wire cuts (`(wireCutCosts N e).Nonempty`), noted wire/fan-in multiplicity in `Depth5ArithFloor` summaries, and noted `Cslib` `.not`-counting depth on `secp256k1_exact_formula_output_depth`.

### 2. Phase 2 Wave 7 — 100% Pure Hardness (4 New Modules, +16,161 LOC → 53 Submodules / 54 Files, ~116.5k LOC!)
All four Phase 2 Wave 7 modules —
[`CommunicationFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/CommunicationFloor.lean) (769 LOC, 2.97s on `mac`),
[`BranchingProgramFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/BranchingProgramFloor.lean) (761 LOC, 3.18s on `mac`),
[`MonotoneCircuitFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/MonotoneCircuitFloor.lean) (2,667 LOC, 3.78s on `mac`), and
[`MAJ3HigherOrderPush.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/MAJ3HigherOrderPush.lean) (11,964 LOC, 27.37s on `mac`) —
compile with **0 errors, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** on `mac`.

#### Four Major Breakthroughs & Honest-Scope Gut-Checks

1. **Communication Complexity, Karchmer–Wigderson Exact Formula Depth & Lindsey Discrepancy (`CommunicationFloor.lean`):**
   - **Discovery:** Proved monochromatic rectangle partitions, fooling sets, arbitrary-field log-rank, BOTH directions of the exact **Karchmer–Wigderson theorem** (`kw_exact_formula_depth_iff` bridged onto `FormulaHittingFloor.DeMorganFormula`), and Lindsey inner-product discrepancy (`innerProd_rectBias_le`).
   - **Payoff on `secp256k1`:** Exact **256-bit** deterministic communication floors for `secp256k1` public-key equality and split-key point-sum LSB (fooling set of full size `Secp256k1.n`), plus **64 / 126 / 255-bit** (at `1/2 + 2⁻⁶⁴` / `3/4` / exact) floors for split-key hard-core inner products on `255`-bit `ShortKeys` (`secpDlog P < 2^255`, including `0`)!
   - **Honest scope:** Bounds 2-party communication between split inputs (`P_A`, `P_B`) and De Morgan formula depth via `KW`; does not directly lower-bound general fan-out-arbitrary Boolean circuit depth.

2. **First Unconditional Quadratic DAG Branching Program Lower Bound on `secp256k1` (`BranchingProgramFloor.lean`):**
   - **Discovery:** Formalized unrestricted read-many DAG Branching Programs (`BranchingProgram n`, strictly stronger than De Morgan formulas: `deMorganFormula_to_bp`, `bp_strict_leaf_size`) and proved Nečiporuk's exact `(c + 2)^(2c + 1)` block-counting theorem (`neciporuk_bp_block_bound`, `neciporuk_bp_lower`), proving **`m² / 8 ≤ P.size`** for pairwise distinctness of `2 ≤ m ≤ 2^120` valid compressed `secp256k1` keys (`secp256k1_batch_distinct_bp_quadratic`, `elemDistinct_no_linear_bp`, `Ω(N² / log² N)` on growing widths), PLUS exponential key-split streaming (`OBDD`, `L` read before `Lᶜ`) floors (`Nat.choose (2^240) (m / 2)` cut width & **256 bits** of streaming memory for split-key equality)!
   - **Honest scope:** Quadratic `m² / 8` holds for multi-key batch distinctness (`2 ≤ m ≤ 2^120`) in unrestricted read-many Branching Programs (not general Boolean circuits, and growing-width bound is `Ω(N² / log² N)` in total bits `N = 2km`).

3. **Razborov Exponential Monotone Circuit Floor + Berkowitz Slice-Function `NOT`-Gate Isolation (`MonotoneCircuitFloor.lean`):**
   - **Discovery:** Machine-checked the full **Erdős–Rado Sunflower Lemma** (`erdos_rado_sunflower_lemma`) and **Razborov–Alon–Boppana Exponential Monotone `k`-Clique Lower Bound** (`2^(t · 2^t) ≤ C.binarySize`, `razborov_clique_superpoly_monotone_lower`, concrete **`2^384 ≤ C.binarySize`** at `N = 2^56, k = 2^14`), paired with **Berkowitz's Slice-Function Theorem** directly on `Cslib` `BoolCircuit n 1` (`berkowitz_slice_monotone_simulation`: `≤ 2s + 2n³ + 2n² + 4n + 4`)!
   - **Honest scope:** `cliqueFn` is not a slice function, so Razborov's exponential floor rules out `.not`-free circuits without separating `NP` from `P/poly` — and Berkowitz's theorem proves formally inside Lean why `.not` / non-slice structure is the exact missing separator.

4. **All-8.99-Billion-Monomial Degree-≤ 5 `PTF` Kill (`deg ≥ 6`), Depth-2 `TC⁰` Size `≥ 4`, Sensitivity `≥ 172` on `isValidSecpX` & Multi-Error Dual-Slab `MAJ_3` on `lsb(k)` (`MAJ3HigherOrderPush.lean`):**
   - **Discovery:** Because `Secp256k1.p ≡ 3 (mod 4)`, `-1` is a quadratic non-residue mod `p`, allowing kernel certification of BOTH valid AND invalid `x` via a single modular squaring! Combining that with our iterated discrete-derivative Farkas engine (`polyDiffLastIter`, `k = 4`, `254` alternating 4-cubes = `4,064` field elements `< p`) refuted **EVERY unrestricted degree-`≤ 5` `PTF` across ALL `8,987,138,113` degree-`≤ 5` monomials on ALL 256 bits (`6 ≤ P.totalDegree`)** on `isValidSecpX` with ZERO window restriction! Also proved **`≥ 5` errors** across deg-2 `PTF`s / `LTF`s / `OR_3` / `AND_3` / all 16 two-LTF combiners / `TC0Circuit 256 2` (`4 ≤ C.size`), boosted concrete point sensitivity to **`≥ 172`** (`67.2%` of all 256 bits) at valid `x = 10144602`, and upgraded single-key `lsb(k)` `MAJ_3`/`TH_3 ∘ LTF` unit-`y_par` impossibility (zero `x`-only assumption!) to **`≥ 5` quantitative errors** plus anti-coupled dual parallel-slab / `XOR_2` collapse & low-32 elimination for lone-unit `|w_3 256| = 1`!
   - **Honest scope:** Degree `≥ 6` across all 256 bits applies to `isValidSecpX` (`y² = x³ + 7 (mod p)`), where unrestricted `x`-cube sampling needs no discrete log; single-key `lsb(k)` still remains at full deg-2 across all 256 bits + low-32 deg-3 + zero-`x`-only `MAJ_3` unit-`y_par` / lone-unit low-32 kills.

---

## Carbon Wave 7 Audit & Phase 2 Wave 8 Field Notes: Quantum Query Floors, Propositional Resolution (`BSW` + 3D-Grid Tseitin), Hao Huang's 2019 Sensitivity Theorem, and `≥ 5`-Error Degree-5 `PTF` / 4-Gate `TH_t^4` Depth-2 `TC⁰` (Dec 2026)

### 1. Independent Gemini 4 Carbon Adversarial Audit Verdict (Wave 7, Commit `7ea32e9`)
- **Verdict:** **PASS — 0 critical bugs, 0 major bugs, 0 banned tokens.** All **1,121 / 1,121** total compiled `.thmInfo` constants (**292** public + **829** private via `import all`) across all 4 Wave 7 modules verified strictly on `[propext, Classical.choice, Quot.sound]` on `mac` (7 for 7 clean Carbon audits across Waves 1–7!).
- **All 4 non-blocking polishes applied:** fixed the prose monomial count (`8,969,549,057` → exact `8,987,138,113 ≈ 8.99B`, `177,246,721` → `177,589,057`, `2,796,289` → `2,796,417`) across `MAJ3HigherOrderPush.lean`, `TC0Depth2Push.lean`, and summaries; qualified batch `OBDD` summaries with key-split ordering (`L` before `Lᶜ`); added top module header to `CommunicationFloor.lean`; and noted `255`-bit `ShortKeys` on `secp256k1_split_key_inner_prod_distributional_comm`.

### 2. Phase 2 Wave 8 — 100% Pure Hardness (4 New Modules, +17,695 LOC → 57 Submodules / 58 Files, ~134.3k LOC!)
All four Phase 2 Wave 8 modules —
[`QuantumQueryFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/QuantumQueryFloor.lean) (1,014 LOC, 3.53s on `mac`),
[`ResolutionProofFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ResolutionProofFloor.lean) (1,759 LOC, 6.84s on `mac`),
[`DecisionTreeSpectralFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/DecisionTreeSpectralFloor.lean) (4,232 LOC, 5.04s on `mac`), and
[`TC0Depth2Push.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/TC0Depth2Push.lean) (10,690 LOC, 21.12s on `mac`) —
compile with **0 errors, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** on `mac`.

#### Four Major Breakthroughs & Honest-Scope Gut-Checks

1. **Quantum Query Complexity: BBCMW Polynomial Method, Ambainis Adversary & Zero-Speedup `secp256k1` Summation (`QuantumQueryFloor.lean`):**
   - **Discovery:** Formalized unitary quantum query algorithms over `ℂ`, proved BBCMW (`deg ≤ 2T`) and Ambainis's unweighted adversary bound (`ambainis_adversary_lower_bound`), proving **zero Grover speedup** (**`m / 2` quantum queries** for any error `< 1/2`) on `m`-point `secp256k1` summation, **Grover optimality** (`T > 2^122` at `1/3` error / `T ≥ 2^127` exact for unstructured 256-bit search), and concrete `isValidSecpX` floors (real approx degree `≥ 6`, **`≥ 7` exact quantum queries** / **`≥ 3`** at `1/10` error via the 172 certified neighbors)!
   - **Honest scope:** Black-box unstructured query lower bounds do not contradict Shor's algorithm, which exploits the Abelian group structure `(ZMod n, +)` via QFT outside the unstructured query model.

2. **Propositional Proof Complexity: Resolution & Ben-Sasson–Wigderson (2001) + 3D-Grid Tseitin (`ResolutionProofFloor.lean`):**
   - **Discovery:** Formalized propositional CNF, general-DAG `ResProof`, `TreeResProof`, soundness & completeness, BOTH Tree-Like and General-DAG **Ben-Sasson–Wigderson size-width tradeoffs** (catching & proving the exact intermediate recurrence `max (initWidth F) d + b`), and Atserias–Dalmau Prover–Delayer width games — yielding unconditional **exponential general-DAG Resolution size floors** on Binary `PHP` (`2^⌊2^r / (64 r)⌋`), width-8 threshold `PHP` (`2^⌊s / 256⌋`), and **3D-torus Tseitin + local `secp256k1` point-sum parity contradictions** (`2^⌊m / 7776⌋` for `m ≥ 12`, reducing locally via `curveChecks_iff` to 3D-torus `tseitinCNF`; bit-blasted EC scalar-mul Resolution remains open)!
   - **Honest scope:** Seals propositional Resolution right alongside `ProofComplexityFloor`'s algebraic `NS`/`PC`; geometric Cutting Planes (`CP`) + feasible interpolation was completed in Wave 9 (`CuttingPlanesFloor.lean`).

3. **Hao Huang's (2019) Sensitivity Theorem & Full Sensitivity Conjecture Web (`DecisionTreeSpectralFloor.lean`):**
   - **Discovery:** Machine-checked Hao Huang's 2019 Sensitivity Theorem (`A_n² = n · I` + parity-sign involution `V_+ ≃ₗ[ℝ] V_-` → `√deg(f) ≤ s(f)`) AND the complete approximation-theory stack (**Bernstein**, **Markov Brothers**, **Ehlich–Zeller**, **Nisan–Szegedy** `bs(f) ≤ 2 · deg(f)²`), resolving the full **Sensitivity Conjecture** inside Lean 4 (`bs ≤ 2s⁴`, `C ≤ 2s⁵`, `D ≤ 4s⁹`)!
   - **Concrete `secp256k1` payoff:** On 256-bit `isValidSecpXBool`, proved **`172 ≤ s, bs, C, D`** (172-query deterministic decision-tree depth!) AND upgraded exact real polynomial degree from `≥ 6` to **`10 ≤ exactRealDeg isValidSecpXBool`** via Nisan–Szegedy!
   - **Honest scope:** `172 ≤ D` and `10 ≤ exactRealDeg` hold for `isValidSecpXBool` (`y² = x³ + 7 (mod p)`); single-key `lsb(k)` bit extensions sit at `3 ≤ exactRealDeg, D` and `2 ≤ s, bs, C`, with `256 ≤ ∑ j, dtDepth (bits j)` across all 256 bits recovering `k`.

4. **`≥ 5` Errors Across All 8.99 Billion Degree-`≤ 5` Monomials on `isValidSecpX` & 4-Gate `TH_t^4 ∘ LTF` on `lsb(k)` (`TC0Depth2Push.lean`):**
   - **Discovery:** Five pairwise-disjoint alternating 4-cube Farkas blocks (`20,320` verified in-field elements `< p`) proved **`≥ 5` quantitative in-field errors across ALL `8,987,138,113` degree-`≤ 5` `PTF` monomials** on `isValidSecpX`, mirrored all-256-bit `MAJ_3`/`TH_3 ∘ LTF` unit-top-bit `≥ 5`-error kills & lone-unit dual-slab collapse onto `isValidSecpX` (zero `x`-only assumption!), AND made the first breach into **4-gate symmetric depth-2 `TC⁰` (`TH_t^4 ∘ LTF`, `t ∈ {1..4}`)** on single-key `secp256k1` `lsb(k)` (`≥ 123` monotone errors, exact `(2, 2)` balance for `OR_4`/`AND_4`, lone-unit collapse & `x`-only `≥ 3`-error / low-32 dual-slab kills)!
   - **Honest scope:** Unrestricted 4-gate `TH_t^4 ∘ LTF` on single-key `lsb(k)` remains open for `(2, 2)` sign splits and `(3, 1)` splits without an `x`-only gate.

---

## Carbon Wave 8 Audit & Phase 2 Wave 9 Field Notes: Cutting Planes & Krajíček Interpolation (`> 2^383` Clique-Coloring Res), Nisan–Wigderson + `secp256k1` GL-PRG, Spectral Expanders & `Secp256k1` Paley Cayley (`2^Ω(N)` Tseitin), and `401 ≤ C.size` + Markov `8 ≤ notGateCount` / `9 ≤ C.depth` on Raw Silicon (Dec 2026)

### 1. Independent Gemini 4 Carbon Adversarial Audit Verdict (Wave 8, Commit `6062501`)
- **Verdict:** **PASS — 0 critical bugs, 0 major bugs, 0 banned tokens.** All **1,318 / 1,318** compiled `.thmInfo` constants (**367** public + **951** private, **1,816** total constants via `import all`) across all 4 Wave 8 modules verified strictly on `[propext, Classical.choice, Quot.sound]` on `mac` (**8 for 8 clean Carbon audits across Waves 1–8!**).
- **All 3 non-blocking polishes applied:** added the Part 3 `TH_t^4 ∘ LTF` sub-regime qualifiers to `README.md`, added explicit `secp256k1GridCNF_unsat` in `ResolutionProofFloor.lean` + clarified local existential pair-count elimination in docs, and expanded `QuantumQueryFloor.lean`'s top docstring into a structured module header.

### 2. Phase 2 Wave 9 — 100% Pure Hardness (4 New Modules, +10,026 LOC after `a7d1034` → 61 Submodules / 62 Files, ~144.4k LOC!)
All four Phase 2 Wave 9 modules —
[`CuttingPlanesFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/CuttingPlanesFloor.lean) (1,797 LOC after fan-in-`≤ 2` remediation `a7d1034`, 5.10s on `mac`),
[`HardnessRandomnessFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/HardnessRandomnessFloor.lean) (680 LOC, 2.88s on `mac`),
[`ExpanderSpectralFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ExpanderSpectralFloor.lean) (2,383 LOC, 4.85s on `mac`), and
[`ConcreteCircuitDepthPush.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ConcreteCircuitDepthPush.lean) (5,166 LOC, 4.62s on `mac`) —
compile cleanly in **2.8s–5.1s each** with **0 errors, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** on `mac`.

#### Four Major Breakthroughs & Honest-Scope Gut-Checks

1. **Geometric Proof Complexity: Cutting Planes, `PHP` Separation & Krajíček `> 2^383` General-DAG Resolution Floor (`CuttingPlanesFloor.lean`):**
   - **Discovery:** Formalized Chvátal–Gomory Cutting Planes (`CPProof`), linear simulation of Resolution (`(4n + 2) · π.size + 1`), explicit polynomial-size `CP` refutation of `PHP m` (`≤ 4(m + 1)³ + 6` lines, exponentially separating `CP` from tree-like Resolution), **Krajíček (1997) Monotone Feasible Interpolation** compiling ANY general-DAG Resolution proof of a monotone split CNF into a `MonotoneCircuit` of `≤ 2` binary gates per step — wired straight into `MonotoneCircuitFloor` to prove **unconditional strict `2^383 < π.size`** on `CliqueColoringCNF (2^56) (2^14)` (plus exponential family `(2^(9t+2), 2^(2t+2))`) — AND **Pudlák (1997) fan-in-`≤ 2` `MonotoneRealCircuit` interpolation** for `CPProof` (`C.size ≤ (nx + 1) * p.size`, remediated after Carbon Wave 9 caught unconstrained `arity` in `MonotoneIntGate`) + `secp256k1` bounded-carry integer-linear proof bridges!
   - **Honest scope:** General-DAG exponential separation for unary `PHP` (Haken 1985) remains separate from tree-like/binary/threshold `PHP`; Pudlák's interpolation transfers fan-in-2 `MonotoneRealCircuit` lower bounds to `CP` proof-size lower bounds (via `CP` upper → `MonotoneRealCircuit` upper), rather than using ordinary Boolean `MonotoneCircuit` bounds.

2. **Hardness vs. Randomness: Nisan–Wigderson PRG, Blum–Micali Stretching & Concrete `secp256k1` GL-PRG (`HardnessRandomnessFloor.lean`):**
   - **Discovery:** Explicit polynomial Nisan–Wigderson designs over `ZMod q` (`q^(k+1)` blocks of size `q` on `q²` coordinates with overlap `≤ k`), full hybrid + Yao next-bit circuit reduction directly on `Cslib` `BoolCircuit` (`nw_prg_security_circuit` with explicit lookup-table gate budget), Blum–Micali `L`-bit sequential stretching (`bmStretch_distAdv_le_circuit`), AND concrete Bitcoin **`secp256k1` Goldreich–Levin PRG (`secp256k1GLPRG`)** wired straight into `GoldreichLevin` ECDLP key recovery with **`≤ 2` extra gates**!
   - **Honest scope:** The `secp256k1` seed space is `ZMod n × {0,1}^256` (`n · 2^256` seeds), and the 770-bit ideal experiment preserves the encoded public point `k • G` and mask `r` while replacing only the final hard-core bit `⟨k, r⟩ mod 2` with a uniform coin flip.

3. **Spectral Graph Theory, Cheeger, `Secp256k1` Paley Cayley Expander & Optimal `2^(Ω(N))` Expander Tseitin (`ExpanderSpectralFloor.lean`):**
   - **Discovery:** Machine-checked `d`-regular spectral expansion, **Expander Mixing Lemma**, **Discrete Cheeger Inequality** (`cheeger_balanced_cut`), explicit **Paley spectral expanders** (`A² f + A f = ((q - 1) / 4) f` with zero complex Gauss sums!), rapid `λ^t` random-walk mixing, AND an unexpected Bitcoin gem: because **`Secp256k1.n % 4 = 1`**, `secp256k1PaleyCayley` is an **unconditional Paley Cayley spectral expander directly on Bitcoin's entire `Secp256k1.Subgroup`** with `λ < 2⁻¹²⁷` and 2-step `TV ≤ 2⁻¹²⁷` (alongside the 4-regular GLV Cayley graph `{±G, ±λG}`)! Wiring Cheeger into `ResolutionProofFloor` upgrades Wave 8's 3D-grid `2^(Ω(N^(1/3)))` to **optimal `2^(Ω(N))` linear-exponent general-DAG Tseitin Resolution** (`exp(((1 - λ)² d / 324) N) ≤ p.size`)!
   - **Honest scope:** `secp256k1PaleyCayley` is dense (degree `(n - 1) / 2`); bounding the spectral gap of the sparse 4-regular GLV Cayley graph `{±G, ±λG}` remains open.

4. **Raw Unrestricted `Cslib` Silicon Breakthroughs: `401 ≤ C.size` on `SolvesSecpExact` & `9 ≤ C.depth` + Markov `8 ≤ notGateCount` (`265 ≤ C.size`) on `isValidSecpXBool` (`ConcreteCircuitDepthPush.lean`):**
   - **Discovery:** Directly assaulted raw unrestricted `Cslib` De Morgan circuits on Bitcoin's concrete `secp256k1` curve:
     - **Breaking the 400-Gate Barrier on `SolvesSecpExact` (`BoolCircuit 513 256`):** Pure/mixed `D₂` output-child prohibition + tightened pigeonhole (`33 ≤ 2 * |D₂P| + |D₂M|`) pushes unconditional exact ECDLP gate count from `392` all the way to **`401 ≤ C.size`** (`801 + |D₁U| ≤ 2 * C.size`)!
     - **Unconditional `9 ≤ C.depth` on `isValidSecpXBool` (`BoolCircuit 256 1`):** Zero-`.not` full-binary-tree monotonicity contradiction proves `9 ≤ C.depth` (beating the information-theoretic `log₂ 256 = 8`, plus `k + 1 ≤ C.depth` for `2^k`-point `secp256k1` summation)!
     - **Markov's (1957) Inversion Complexity Theorem (`countDrops + 1 ≤ 2^(notGateCount C)`):** Coupled with a kernel-checked `256`-vertex `128`-drop monotone chain on `isValidSecpXBool`, unconditionally forces **`8 ≤ notGateCount C`** — literally the **universal maximum number of `.not` gates for ANY 256-bit Boolean function** — plus **`257 ≤ binaryGateCount C`** (bipolar-frontier non-unateness across all 256 bits) = **`265 ≤ C.size`**!
   - **Honest scope:** These bounds hold over unrestricted `Cslib` De Morgan fan-in-2 circuits (`U_2 = {AND, OR, NOT}`); breaking past `2n` over the full 16-gate basis `B_2` (with unit-cost `XOR`) was completed in Wave 10 (`FullBasisGateElimFloor.lean`).

---

## Carbon Wave 9 Audit (Remediated `a7d1034`) & Phase 2 Wave 10 Field Notes: LFKN Sum-Check & Shamir `IP = PSPACE`, Bonami–Beckner / `KKL` / `BLR`, Coding Theory + Impagliazzo Hardcore & Yao XOR on `Cslib`, and Breaking Strictly Past `2n` in Full 16-Gate `B_2` (Dec 2026)

### 1. Independent Gemini 4 Carbon Adversarial Audit Verdict (Wave 9, Commits `9f2d3af` → `a7d1034`)
- **Initial finding caught by Carbon (`9f2d3af`):** `[MAJOR-1]` — `MonotoneIntGate` in Part 4 of `CuttingPlanesFloor.lean` (Pudlák real interpolation) left `arity : ℕ` unconstrained, which would let a single unbounded-arity gate collapse real-circuit size to `1`. (All concrete & exponential lower bounds across all 4 modules passed with zero defects.)
- **Remediation (`a7d1034`) & Re-Verification Verdict:** **PASS — 0 critical bugs, 0 major bugs, 0 banned tokens.** Enforced `arity_le_two : arity ≤ 2` on `MonotoneIntGate` with a genuine fan-in-2 fold yielding `C.size ≤ (nx + 1) * p.size`; Carbon re-verified all **1,436 / 1,436** `.thmInfo` and **540 / 540** safe `.defnInfo` declarations via `import all` strictly on `[propext, Classical.choice, Quot.sound]` (**9 for 9 Waves PASS!**). Remaining two minor doc polishes (`[MINOR-1]` Markov formula in `ConcreteCircuitDepthPush.lean:5108`, `[MINOR-5]` LOC note above) applied in Wave 10.

### 2. Phase 2 Wave 10 — 100% Pure Hardness (4 New Modules, +13,780 LOC → 65 Submodules / 66 Files, ~158.2k LOC!)
All four Phase 2 Wave 10 modules —
[`SumcheckIPFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/SumcheckIPFloor.lean) (743 LOC, 2.55s on `mac`),
[`BooleanFourierFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/BooleanFourierFloor.lean) (862 LOC, 3.74s on `mac`),
[`CodingYaoXORFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/CodingYaoXORFloor.lean) (2,559 LOC, 3.70s on `mac`), and
[`FullBasisGateElimFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/FullBasisGateElimFloor.lean) (9,616 LOC, 8.90s on `mac`) —
compile with **0 errors, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** on `mac`.

#### Four Major Breakthroughs & Honest-Scope Gut-Checks

1. **Interactive Proofs: LFKN (1992) Sum-Check, Shamir `IP = PSPACE` Linearization & `< 2⁻²⁴⁵` `secp256k1` Curve-Residual Sum-Check (`SumcheckIPFloor.lean`):**
   - **Discovery:** Formalized multi-round adaptive Sum-Check (`sumcheck_completeness`, `sumcheck_soundness`: `≤ n * d / |F|`), `#SAT` arithmetization, Shamir's degree-reduction linearization (`linearize`, `linearizeAll`, `qbfForallStep`), direct bridge onto `AlgebrizationBarrier.multilinearExt` (`256 / p < 2⁻²⁴⁷`), and concrete 512-bit `secp256k1` curve-residual polynomial Sum-Check (`secpCurveBitPoly`, individual degree `≤ 3`, completeness `1`, soundness `1536 / p < 2⁻²⁴⁵`)!
   - **Honest scope:** Over `ZMod Secp256k1.p`, integer counts on the full 256-bit cube can wrap mod `p` (since `Secp256k1.p < 2^256`); the soundness bound applies to false field-sum claims mod `p`, and `secpCurveBitPoly` sums the algebraic curve residual `y² - x³ - 7` mod `p` rather than the `{0,1}` point-counting indicator.

2. **Analysis of Boolean Functions: Bonami–Beckner Hypercontractivity, `KKL` (`1/64`) & `BLR` Linearity Testing (`BooleanFourierFloor.lean`):**
   - **Discovery:** Machine-checked elementary inductive `(2, 4)`-Hypercontractivity (`bonami_beckner_2_4`), Bonami's `9^d` `L₄` bound, ternary duality & `δ^(3/2)` small-set energy, **KKL Maximum-Influence Theorem** with explicit constant **`1/64`** + Friedgut concentration, exact **BLR Linearity Testing** (`1/2 + (1/2) ∑ f̂(S)³`) bridged to `GoldreichLevin`, and concrete `secp256k1` non-linearity (`isValidSecpXBool` BLR `≤ 1 - 5/2^256`, every total extension of compressed `lsb(k)` strictly `< 1`)!
   - **Honest scope:** `isValidSecpXBool` BLR upper bound uses five disjoint certified bit-flip edges (`≤ 1 - 5/2^256`); bounding BLR acceptance away from `1` by a constant (e.g. `≤ 3/4`) on concrete 256-bit `isValidSecpXBool` remains open.

3. **Algebraic Coding Theory, Locally Decodable Codes (`LDC`) & Yao's XOR Lemma on `Cslib` (`CodingYaoXORFloor.lean`):**
   - **Discovery:** Proved Singleton, Hamming, Plotkin, and Johnson list-decoding bounds; Reed–Solomon MDS & Berlekamp–Welch unique decoding (instantiated on `ZMod Secp256k1.p`); 2-query Hadamard LDC (instantiated on 256-bit `secp256k1` secret keys); constructive **Impagliazzo (1995) Hardcore-Set Lemma** (`O(1 / (δ² ε²))` clipped-weight potential + Chebyshev set rounding); AND end-to-end **Yao's XOR Lemma on `Cslib` `BoolCircuit`** (with explicit `exists_majVote_circuit`) amplifying weak hardness exponentially as `(1 - δ)^k + ε` on `k`-tuple `secp256k1` secret-LSBs and Goldreich–Levin hard-core bits!
   - **Honest scope:** Conditional hardness amplification (transforms weak single-instance `secp256k1` hardness into exponentially tight `k`-fold XOR indistinguishability); does not by itself prove single-instance `secp256k1` hardness. Note that `weak_hardness_to_yao_xor_cslib` works directly on `IsHardcoreMeasure` (incurring zero `|ℱ|` vs. `|Ω|` rounding restriction), while standalone `hardcore_measure_to_hardcore_set` applies in the Chebyshev regime `|ℱ| ≪ η² δ² |Ω|`.

4. **Breaking Strictly Past `2n` in the Full 16-Gate `B_2` Basis (With Unit-Cost `XOR`/`XNOR`!) (`FullBasisGateElimFloor.lean`):**
   - **Discovery:** Formalized straight-line `B2Circuit` with bi-directional `Cslib` embedding (`4×` exact `Parity` separation: `n - 1` in `B_2` vs `4(n - 1)` in `U_2`), Schnorr's `2n - 3` (`MOD_3` & multi-point `secp256k1`), **`2.5n - 3d`** subspace elimination on **Affine Dispersers** (plus existence `2.5n - O(log n)`), **explicit `2.2n - 4.4` (`11n - 22 ≤ 5 * C.size`) + `n - 2` multiplicative complexity** on `MOD_3` (`2.2m - 4.4` in point count `m` on `m`-point `secp256k1` summation), Paul's `SA_k` / `ISA_k` (`2n - Θ(log n)` memory-access bounds) + `secp256k1`-addressed key lookup, AND concrete unconditional full-`B_2` floors directly on Bitcoin's `secp256k1` (`SolvesSecpExactB2`: every output `depth ≥ 2` & **`257 ≤ C.size`**; `isValidSecpXBool`: **`8 ≤ C.depth`** & **`256 ≤ C.size`**, beating the `255`-gate spanning-tree barrier even with unit-cost `XOR`)!
   - **Honest scope:** `2.5n - 3d` holds for any `d`-affine disperser (non-constructively via counting for `d = O(log n)`); our explicit concrete multi-point `secp256k1` full-`B_2` bound is `2.2m - 4.4` (`11m - 22 ≤ 5 * C.size`), and single-key `SolvesSecpExactB2` was lifted to `342` gates in Wave 11 (`ConcreteHardnessPush2.lean`).

---

## Carbon Wave 10 Audit & Phase 2 Wave 11 Field Notes: Sum-of-Squares (`SoS`) & Grigoriev `Ω(N)`, Fine-Grained Complexity (`SETH → OV`, `APSP`, Erickson `Ω(n²)` `3SUM`), Streaming & `AMS` `F₂` Sketching, and Degree-`6` `PTF` / `342`-Gate Full-`B_2` Silicon Breakthrough (Dec 2026)

### 1. Independent Gemini 4 Carbon Adversarial Audit Verdict (Wave 10, Commit `ec75141`)
- **Verdict:** **PASS — 0 critical bugs, 0 major bugs, 0 Lean-module defects, 0 banned tokens.** All **2,256 / 2,256** compiled declarations (public + private `.thmInfo` and safe `.defnInfo` via `import all`, including all `9,616` lines of `FullBasisGateElimFloor.lean`) verified strictly on `[propext, Classical.choice, Quot.sound]` on `mac` (**10 for 10 Waves PASS!**).
- **All 3 non-blocking doc polishes applied:** clarified `secpCurveBitPoly` residual sum wording, distinguished `m`-point vs. `n`-bit and `SA_k`/`ISA_k` `2n - Θ(log n)` memory-access bounds in `MAP.md`/`README.md`/`RhoFloor.lean`, and noted `IsHardcoreMeasure` vs. Chebyshev set rounding above.

### 2. Phase 2 Wave 11 — 100% Pure Hardness (4 New Modules, +13,222 LOC → 69 Submodules / 70 Files, ~171.5k LOC!)
All four Phase 2 Wave 11 modules —
[`SumOfSquaresFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/SumOfSquaresFloor.lean) (879 LOC, 4.82s on `mac`),
[`FineGrainedComplexityFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/FineGrainedComplexityFloor.lean) (2,128 LOC, 5.04s on `mac`),
[`StreamingSketchFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/StreamingSketchFloor.lean) (2,372 LOC, 3.74s on `mac`), and
[`ConcreteHardnessPush2.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ConcreteHardnessPush2.lean) (7,843 LOC, 20.63s on `mac`) —
compile with **0 errors, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** on `mac`.

#### Four Major Breakthroughs & Honest-Scope Gut-Checks

1. **Semidefinite / Sum-of-Squares (`SoS`) Proof Complexity & Grigoriev (2001) `Ω(N)` Floor (`SumOfSquaresFloor.lean`):**
   - **Discovery:** Completed the **Proof Complexity Quartet** (`NS`/`PC` + `Resolution` + `CP` + **`SoS`**): formalized degree-`2D` `SoSRefutation` and `PseudoExpectation` duality (`pseudoExpectation_refutes_sos`), multilinear reduction modulo `X_e² - 1`, and Grigoriev's exact equivalence-class rank-1 PSD construction proving **`D ≥ (1 - λ) · d · |V| / 24`** on any `(V, d, λ)`-expander Tseitin system — instantiated unconditionally on Paley graphs (`D ≥ q² / 384`), `secp256k1LabeledPaley`, Bitcoin's `secp256k1PaleyCayley`, and local curve-sum polynomial encodings!
   - **Honest scope:** Bounds algebraic degree `D` of equality `SoS` refutations on expander parity systems (connecting directly to `ExpanderSpectralFloor.expanderCurveChecks`); bit-blasted EC scalar-multiplication `SoS` remains open.

2. **Fine-Grained Complexity (`SETH → OV`, `APSP ↔ MinPlus ↔ NegTri`), Erickson `Ω(n²)` Linear Decision Trees & `secp256k1` `k-SUM` (`FineGrainedComplexityFloor.lean`):**
   - **Discovery:** Machine-checked Williams's (2005) split-half `SETH → OV` reduction (all `n`, odd & even), Vassilevska Williams & Williams's (2010) subcubic equivalence triangle (`APSP ↔ MinPlusMatMul ↔ NegativeTriangle` including block-oracle subcubic call accounting), **Erickson's (1999) unconditional `n(n + 1)/2` (`3SUM`) & general fixed-`k` `k-SUM` homogeneous `k`-sparse linear decision-tree lower bounds**, exact modular `k-SUM` → `secp256k1` zero-sum equivalence, and Wagner `k`-tree generalized birthday exact expectations (`1` root match, `(2k - 1) L` expected entries)!
   - **Honest scope (two formal counterexamples proved in-file!):** `secp256k1_3sum_quadratic_counterexample` proves Erickson's asymptotic real quadratic bound does NOT naively transfer to canonical exponents over a fixed finite scalar field `ZMod Secp256k1.n`; `birthday_size_can_miss` shows deterministic pigeonhole at `2^(b/2)` can miss, motivating Wagner's exact independent-uniform expectation theorems (which count list entries rather than machine instructions).

3. **Streaming Algorithms, `INDEX`, `AMS` `F₂` Tug-of-War Sketching & `secp256k1` Public-Key Streams (`StreamingSketchFloor.lean`):**
   - **Discovery:** Exact `p`-pass streaming-to-communication reduction (`≤ (2p - 1) * S` with zero `+1`-bit loss via Bob-local-output bounds), 1-way `INDEX_N` & `F_∞` duplicate-detection floors (`N ≤ S` exact, `N / 4 ≤ S` randomized at error `≤ 1/16`), **Alon–Matias–Szegedy (`AMS` 1999) `F₂` Tug-of-War Sketch** with explicit 4-wise independent `±1` hash over `GaloisField 2 k` + `O(log m)`-bit per-copy streaming realization (public-coin `4k`-bit `GF(2^k)` seed; exponentially separating `F₂` from `F_∞`), AND concrete `secp256k1` streaming space floors (1-pass duplicate compressed-key `m ≤ S` exact / `m / 4 ≤ S` randomized for `m ≤ 2^240`; multi-pass split-key equality/sum-LSB `256 ≤ (2p - 1) * S` & inner-product `64 / 126 / 255 ≤ (2p - 1) * S`)!
   - **Honest scope:** Multi-pass split-key streaming floors bind split-stream encodings (`streamA x ++ streamB y`); duplicate-key `Ω(m)` lower bounds apply to 1-pass streaming detection (`F_∞ ≥ 2`).

4. **Concrete 256-Bit `secp256k1` Breach Into Degree-`6` `PTF`s, 4-Gate `TH_t^4 ∘ LTF` on `isValidSecpX` & `+85`-Gate `342 ≤ C.size` Full-`B_2` Silicon Breakthrough (`ConcreteHardnessPush2.lean`):**
   - **Discovery:** Three concrete breakthroughs in one module:
     - **First Breach Into Degree-`6` `PTF`s on `isValidSecpX`:** Using 4-cube `Δ^4` derivatives + kernel-checked Farkas certificates, refuted ALL degree-`≤ 6` PTFs on `isValidSecpX` whose `Δ^4` lies in all-252-bit cyclic-adjacent pairs OR dense low-32 / low-24 windows (even in-field `< p`)!
     - **First Breach Into 4-Gate `TH_t^4 ∘ LTF` on `isValidSecpXBool`:** Exact `t ↔ 5 - t` duality, **`≥ 2,880` in-field errors** for monotone-top circuits, forced `(2, 2)` balance for `OR_4`/`AND_4`, lone-unit collapse, `≥ 5`-error top-0 unit kills & dual-slab collapse, plus deeper `lsb(k)` `TH_t^4` low-24 multi-error kills!
     - **Huge `+85`-Gate Full-`B_2` Silicon Breakthrough:** Using a compact 33-point `secp256k1` differential-Hamming certificate (`∀ a < b, 3 ≤ popcount(v_a ⊕ v_b)`), proved no two mixed-linear outputs of `SolvesSecpExactB2` can share an internal gate (`|L_mix| ≤ |I|`), pushing exact `secp256k1` ECDLP in the **full 16-gate `B_2` basis (unit-cost `XOR`/`XNOR`!)** from `257` all the way to **`342 ≤ C.size`** (`384 ≤ C.size + linOut`), AND lifted `isValidSecpXBool` in full `B_2` from `256` to **`257 ≤ C.size`** via single-reuse refutation!
   - **Honest scope:** Degree-6 PTF kills in `ConcreteHardnessPush2` cover the cyclic-adjacent and dense low-32 / low-24 `Δ^4` subspaces (**CLOSED below** across all `377,519,940,289` unrestricted 256-bit degree-`≤ 6` monomials in `PTFDeg6All256Push.lean`!); unrestricted `(2, 2)` balanced 4-gate `TH_t^4` without a top-0 gate remains open.

---

## Carbon Wave 11 Audit & Phase 2 Wave 12 Field Notes: Parallel Complexity (`NC¹` / Spira / Valiant), Shannon Submodularity & Shearer/Fano, Exact Yao Minimax & Saks–Wigderson `N^{0.753}`, and Unconditional `267`-Gate `U_2` / `256`-AND / `384`-Gate Full-`B_2` Silicon Breakthroughs (Dec 2026)

### 1. Independent Gemini 4 Carbon Adversarial Audit Verdict (Wave 11, Commit `ecfc034`)
- **Verdict:** **PASS — 0 critical bugs, 0 major bugs, 0 banned tokens.** All **2,076 / 2,076** compiled declarations (`1,466` theorems + `610` safe definitions via `module` + `import all`) across all 4 Wave 11 modules verified strictly on `[propext, Classical.choice, Quot.sound]` on `mac` with exact `8/8` Linux/`mac` SHA256 parity (**11 for 11 Waves PASS!**).
- **All 4 non-blocking doc/comment polishes applied:** clarified homogeneous `k`-sparse linear queries in `FineGrainedComplexityFloor.lean` and top-level docs, removed two overly conservative `(for N ≥ 8)` / `(for m ≥ 8)` comment parentheticals in `StreamingSketchFloor.lean`, explicitly noted per-copy `4k`-bit public-coin `GF(2^k)` seed in `RhoFloor.lean`, and replaced two leftover table-assembly comments in `ConcreteHardnessPush2.lean`.

### 2. Phase 2 Wave 12 — 100% Pure Hardness (4 New Modules, +8,664 LOC → 73 Submodules / 74 Files, ~180.2k LOC!)
All four Phase 2 Wave 12 modules —
[`ParallelNCFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ParallelNCFloor.lean) (697 LOC, 3.69s on `mac`),
[`SubmodularEntropyFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/SubmodularEntropyFloor.lean) (660 LOC, 2.58s on `mac`),
[`RandomizedQueryYaoFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/RandomizedQueryYaoFloor.lean) (2,388 LOC, 3.61s on `mac`), and
[`ConcreteCircuitPush3.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ConcreteCircuitPush3.lean) (4,919 LOC, 13.96s on `mac`) —
compile with **0 errors, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** on `mac`.

#### Four Major Breakthroughs & Honest-Scope Gut-Checks

1. **Parallel Complexity (`NC¹`), Spira Formula Balancing, Valiant DAG Depth-Reduction & Matrix Rigidity (`ParallelNCFloor.lean`):**
   - **Discovery:** Machine-checked Spira's (1971) `O(log L)` formula balancing on `DeMorganFormula` (`depth ≤ 6 * Nat.clog 2 leafSize + 1`, plus converse `leafSize ≤ 2^depth` and family-level `poly_leafSize_iff_log_depth`), Valiant's (1977) DAG depth-reduction lemma (catching the sharp `k = 0` boundary: `dagDepth G < 2^r` for `r`-bit coloring, plus `valiant_dag_depth_reduction_of_le` for inclusive `≤ 2^r`), Valiant matrix rigidity → depth-2 linear circuit size & width lower bounds + counting existence over `𝔽₂` & Bitcoin's `𝔽_p`, and concrete `secp256k1` parallel formula depth floors (`m² ≤ 2^depth` on raw/compressed iterated addition; `768 ≤ ∑ j, 2 ^ (φ j).depth` on exact `secp256k1` formulas)!
   - **Honest scope:** Rigid-matrix existence over `𝔽₂` and `𝔽_p` is proved non-constructively via counting (exhibiting an explicit rigid matrix beating Valiant's parameters remains a celebrated open problem in complexity theory).

2. **Information Theory — Shannon Submodularity, Shearer's Entropy Lemma, Loomis–Whitney & Fano on `secp256k1` (`SubmodularEntropyFloor.lean`):**
   - **Discovery:** Complete finite-domain Shannon entropy calculus (`shannonEntropy_uniform_eq_log2`, `klDiv_nonneg`, `entropy_chain_rule`, `data_processing_inequality`), strong subadditivity (`entropy_submodular`), **Shearer's Entropy Lemma** (`shearer_entropy_lemma`) + combinatorial projection-cardinality & **Loomis–Whitney** inequalities, **Fano's Inequality**, and concrete `secp256k1` information floors (`H(k·G) = log₂ n > 255`, exact `(n - 1) / n` bits of conditional key entropy given affine `x`-coordinate including scalar zero, 513-bit Shearer coordinate-projection floor, and Fano bottleneck key-recovery error lower bounds)!
   - **Honest scope:** Information-theoretic floors bound lossless/lossy channel capacity and projection-cover cardinality without restricting computational time once the full 256-bit public key is observed.

3. **Randomized & Las Vegas Query Complexity — Exact Von Neumann / Yao Minimax, Saks–Wigderson `N^{0.753}` & `secp256k1` `R_ε` Floors (`RandomizedQueryYaoFloor.lean`):**
   - **Discovery:** Full **exact finite Von Neumann & Yao Minimax Theorem** proved via geometric Hahn–Banach (`von_neumann_minimax_equality`, `yao_minimax_exact`, `von_neumann_saddle_point`), zero-speedup `R_ε` & `R_0` on `Parity n` and raw/compressed multi-point `secp256k1` summation, **Saks–Wigderson (1986) `((1 + √33)/4)^h` (`≈ N^{0.7537}`, numeric `(1.68)^h`) balanced `NAND`-tree Las Vegas floor** across ALL zero-error decision trees (including arbitrarily interleaving/redundant trees via `pruneTree` & `collapseTree`), AND concrete star-distribution randomized query floors on `isValidSecpXBool` around `x₀ = 10144602`: `172 (1 - 2ε) ≤ R_ε`, **`58 ≤ R_{1/3}`** (integer query budget), **`138 ≤ R_{1/10}`**, and **`172 ≤ R_0`** Las Vegas!
   - **Honest scope:** Randomized query floors measure bit-query depth to the 256-bit `x`-coordinate input; `R_ε` on `isValidSecpXBool` uses the 172-neighbor star distribution around `x₀ = 10144602` (where exact `D` is also `≥ 172` and `≤ 256`).

4. **Concrete 256-Bit `secp256k1` Silicon Push #3 — Universal `U_2` Inversion–Fan-Out Tradeoff (`267 ≤ C.size`), Exact `256`-AND Multiplicative Complexity & Unconditional `384 ≤ C.size` Full-`B_2` Breakthrough (`ConcreteCircuitPush3.lean`):**
   - **Discovery:** Three headline concrete silicon breakthroughs on Bitcoin's exact 256-bit `secp256k1`:
     - **Universal `U_2` Inversion–Fan-Out Tradeoff (`267 ≤ C.size` on `isValidSecpXBool`):** Clean backward wire-multiplicity induction proves `countDrops f xs ≤ notGateCount C * 2 ^ (binaryGateCount C - (m - 1))` for every `BoolCircuit m 1` (unifying Markov's theorem with read-once tree drop counting), immediately lifting `isValidSecpXBool` in `U_2` from Wave 9's `265` to **`267 ≤ C.size`** (`259 ≤ binaryGateCount` when `notGateCount ∈ {8, 9}`)!
     - **`769`-Point Doubling Chain & `256` Dual-Basis `GF(2)` Relations (`256 ≤ C.nonlinearGateCount`):** Pure-kernel outer-product verification proves all 256 secret-key output bits of `SolvesSecpExactB2` are linearly independent over `GF(2)` modulo all 513-bit affine functions (`secp256k1_exact_b2_no_affine_output`), forcing **exact multiplicative complexity `256 ≤ C.nonlinearGateCount`** and `512 ≤ C.size + |A_out|`!
     - **`140`-Point 8-Octant Verifier (`3 ≤ outputDepths` on AND Outputs, `3 ≤ depth ∨ 512 ≤ size`, & Unconditional `384 ≤ C.size` in Full `B_2`!):** Reusing the first 140 points of `chain769`, a `5.8s` pure-kernel 6-mask verifier proves all 8 `(k_j, coord_a, coord_b)` octants occur for every `j < 256` and `a ≠ b < 512` — forcing `3 ≤ C.outputDepths j` on every AND-type output gate, `512 ≤ C.size` for every depth-`≤ 2` full-`B_2` circuit, AND forbidding mixed-XOR outputs `o_j = c ⊕ v ⊕ x_a` from reading any gate in `I_coord2 ∪ I_coord1_AND`, which combines with self-contained `|L_mix|` injectivity (proved directly from Wave 12's own `769`-point dual-basis theorem `secp256k1_exact_b2_no_pair_xor_affine_nonzero`) to yield **`256 ≤ 2 * |I|` → `384 ≤ C.size` unconditionally in full 16-gate `B_2`!** (`+42` gates over Wave 11's `342`, `+127` gates over Wave 10's `257`, even with unit-cost `XOR`/`XNOR`!)
   - **Honest scope:** `384` is the exact tight optimum of the current coordinate-capacity + `L_mix`-injection + multiplicative-complexity constraints in full `B_2`; breaking past `384` in full `B_2` or past `443` in `U_2` requires further structural elimination or multi-layer gate-elimination arguments.

---

## Carbon Wave 12 Audit & Phase 2 Wave 13 Field Notes: `Res(k)` / Frege / Cook Poly-`EF` `PHP`, Multiparty `NOF` & `BNS` `SYM ∘ AND`, Forster Exact Sign-Rank & Exponential `MAJ ∘ LTF` (`> 2^{119}` on `secp256k1`), and `15`-Deg ANF / `443`-Gate `U_2` Silicon Breakthroughs (Dec 2026)

### 1. Independent Gemini 4 Carbon Adversarial Audit Verdict (Wave 12, Commit `c7e03b9`)
- **Verdict:** **PASS — 0 critical bugs, 0 major bugs, 0 banned tokens.** All **1,203 / 1,203** compiled declarations (`888` theorems + `315` safe defs via `module` + `import all`) across all 4 Wave 12 modules verified strictly on `[propext, Classical.choice, Quot.sound]` on `mac` with exact `11/11` Linux/`mac` SHA256 parity (**12 for 12 Waves PASS!**).
- **Both minor doc polishes applied:** clarified `{0, G}` bit-selector wording in `RandomizedQueryYaoFloor.lean`, added `(integer budget)` to `58 ≤ R_{1/3}` / `138 ≤ R_{1/10}` in `RhoFloor.lean`/`README.md`, and noted self-contained `|L_mix|` injectivity from Wave 12's `769`-point dual-basis theorem above.

### 2. Phase 2 Wave 13 — 100% Pure Hardness (4 New Modules, +11,255 LOC → 77 Submodules / 78 Files, ~191.5k LOC!)
All four Phase 2 Wave 13 modules —
[`ResKAndFregeFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ResKAndFregeFloor.lean) (3,018 LOC, 20.5s verification on `mac`),
[`MultipartyNOFFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/MultipartyNOFFloor.lean) (908 LOC, 2.88s on `mac`),
[`ForsterSignRankFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ForsterSignRankFloor.lean) (3,211 LOC, 5.66s on `mac`), and
[`ConcreteCircuitPush4.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ConcreteCircuitPush4.lean) (4,118 LOC, 17.89s on `mac`) —
compile with **0 errors, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** on `mac`.

#### Four Major Breakthroughs & Honest-Scope Gut-Checks

1. **Proof Complexity Beyond the Quartet — `Res(k)`, Frege & Cook's Poly-Size Extended Frege `PHP` (`ResKAndFregeFloor.lean`):**
   - **Discovery:** Formalized Hilbert-style `FregeProof`, `EFProof` (acyclic sequential extension definitions), and `ResKProof k` (`k`-DNF Resolution) with full soundness and polynomial simulations (`Resolution ≤_p Res(k) ≤_p Frege ≤_p EF`, with `Res(k) ≤_p Frege` polynomial in `p.size`, width `k`, and max `k`-DNF term count `c`). Appended **Cook's (1976) full polynomial-size Extended Frege refutation of `PHP m`** (`p.size ≤ 12000 * (m + 1)^4`, exponentially separating `EF` from tree-like Resolution for all `m ≥ 40` via `ef_exponentially_stronger_than_treeRes`). Proved random-restriction `Res(k)` switching collapse to width-`3d` Resolution and **unconditional exponential `Res(k)` lower bounds** via parallel-edge XOR lifts (avoiding the series-subdivision local-conflict trap!), instantiated on expanders, Paley graphs, and local `secp256k1` curve-sum parity encodings!
   - **Honest scope:** Curve `Res(k)` bounds apply to local XOR-lifted expander curve-sum parity checks (bit-blasted EC scalar-multiplication `Res(k)`/`Frege` remains open); `ef_exponentially_stronger_than_treeRes` separates `EF` from tree-like Resolution (**general-DAG Resolution separation via `binaryPHP` is now CLOSED below** in `EFCookDagSeparation.lean`!).

2. **Multiparty Number-on-Forehead (`NOF`) Communication, `BNS` Discrepancy & `SYM ∘ AND_{k-1}` Circuit Lower Bounds (`MultipartyNOFFloor.lean`):**
   - **Discovery:** Machine-checked `k`-party Number-on-Forehead (`NOFProtocol k`), cylinder-intersection partitions, the exact **Babai–Nisan–Szegedy (1992) cube-norm discrepancy inequality**, exact `GIP_{k, n}` cube average `(1 - 2^{-(k-1)})^n`, `n ≤ 4^{k-1} c` `NOF` lower bounds, **Håstad–Goldmann (1991) `SYM ∘ AND_{k-1}` exponential circuit size lower bounds**, and concrete Bitcoin `secp256k1` short-key split-GIP floors (**`16` bits** 3-party exact `NOF`, **`255` gates** 3-party `SYM ∘ AND_2`, **`2^{63}` gates** 2-party `SYM ∘ AND_1`, plus chunked exponential scaling)!
   - **Honest scope:** `BNS` discrepancy degrades as `4^{-k}` in the number of players `k` (giving super-logarithmic lower bounds up to `k = (1/2 - ε) log₂ n`, matching the famous open `k = ω(log n)` `NOF` barrier).

3. **Forster's (2002) Exact Sign-Rank Theorem, Unbounded-Error `UPP` Communication & Exponential `MAJ ∘ LTF` Floors (`ForsterSignRankFloor.lean`):**
   - **Discovery:** Proved **Forster's (2002) Exact Sign-Rank Theorem (`√(|X| · |Y|) ≤ signRank M · B`)** with the complete zero-general-position Barthe–Forster radial isotropic balancing theorem (`forster_isotropic_subset`, by strong induction on `d` with Sylvester's rank-one determinant lemma, compactness, and flag boundary-vanishing), Forster–Linial–Shraibman margin bound, 4-quadrant dyadic-staircase discrepancy proving **exponential `MAJ ∘ LTF` / `THR_W ∘ LTF` lower bounds with arbitrary unbounded-weight bottom `LTF` gates**, Paturi–Simon `UPP` equivalence (`signRank M ≤ 2^depth`, using the public-transcript output leaf convention yielding `128` vs. `127` for unbroadcast private final output), and concrete Bitcoin `secp256k1` split-key inner-product floors wired directly onto `PTFFloor.evalLTF` on compressed keys: **`2^{127} < signRank`**, **`128 ≤ UPP`**, and **`2^{119} < s` unbounded-weight `LTF` gates**!
   - **Honest scope:** `MAJ ∘ LTF` exponential lower bounds require bounded top threshold weights (`W = s` for `MAJ_s`) on the 2-party split-key inner product; unrestricted unbounded-weight `THR ∘ THR` (`TC⁰_depth2`) on single-key `secp256k1` remains open (Forster's sign-rank barrier).

4. **Concrete 256-Bit `secp256k1` Silicon Push #4 — Schnorr–Boyar–Peralta `15`-Deg ANF/Real & `14`-Nonlinear on `isValidSecpXBool` + `+42`-Gate Jump to `443 ≤ C.size` on Raw `Cslib` `SolvesSecpExact` (`ConcreteCircuitPush4.lean`):**
   - **Discovery:** Two headline concrete breakthroughs directly on Bitcoin's exact 256-bit `secp256k1`:
     - **Schnorr (1988) / Boyar–Peralta–Pochuev (2000) Multiplicative-Degree Theorem (`anfDegree f ≤ C.nonlinearGateCount + 1` & `anfDegree f ≤ exactRealDeg f`) + 15-Dimensional Subcube Near `Secp256k1.p`:** Certified odd `isValidSecpXBool` parity on the 15-dimensional subcube `[2^256 - 2^32 - 16384, 2^256)` (`dirs15 = {0..13, 32}`), proving unconditionally **`15 ≤ anfDegree`**, **`15 ≤ exactRealDeg`** (beating Wave 8's Huang `10 ≤ exactRealDeg` by **`+5` full degrees**!), and **`14 ≤ C.nonlinearGateCount`** in full 16-gate `B_2`!
     - **Monster `+42`-Gate Silicon Breakthrough on Raw `Cslib` `SolvesSecpExact` (`U_2`) — `443 ≤ C.size`!** Using anti-diagonal pair-output-coordinate coverage (`secp256k1_exact_pair_output_coord_pattern`), mixed-partner isolation (`secp256k1_exact_mixed_partner_isolated`), depth-2 pure-operator forcing (`secp256k1_exact_depth2_pure_op_forced`), and active-cone port accounting (`secp256k1_exact_pure_ge_17`), smashed Wave 9's `401`-gate record by **`+42` gates straight to `443 ≤ C.size`** (`+59` gates over `CircuitFloor2`'s `384`)!
   - **Honest scope:** `443 ≤ C.size` applies to raw unrestricted `Cslib` De Morgan `{AND, OR, NOT}` circuits (`U_2`); in full 16-gate `B_2` (unit-cost `XOR`/`XNOR`), Wave 14's `ConcreteCircuitPush5` immediately smashes past `384` all the way to **`449 ≤ C.size`**.

---

## Carbon Wave 13 Audit & Phase 2 Wave 14 Field Notes — **200,000+ LOC MILESTONE!**: Subbotovskaya–Andreev `Ω(n^{5/2})` + Monotone `KW^+`, Sherstov Pattern Matrix Lifting + `DISJ` `Ω(√N)`, 4-Query ALMSS Hadamard PCP, and `449`-Gate Full-`B_2`/`U_2` ECDLP + `267`/`275`-Gate Curve-Check! (Dec 2026)

### 1. Independent Gemini 4 Carbon Adversarial Audit Verdict (Wave 13, Commit `1fc686b`)
- **Verdict:** **PASS — 0 critical bugs, 0 major bugs, 0 banned tokens.** All **1,756 / 1,756** compiled declarations (`1,256` theorems + `500` safe defs via `module` + `import all`) across all 4 Wave 13 modules verified strictly on `[propext, Classical.choice, Quot.sound]` on `mac` with exact `100%` Linux/`mac` SHA256 parity (**13 for 13 Waves PASS!**).
- **All 3 minor doc polishes applied above:** noted max `k`-DNF term count `c` in `Res(k) ≤_p Frege`, clarified "anti-diagonal pair-output-coordinate coverage" for `secp256k1_exact_pair_output_coord_pattern`, and noted the public-transcript output leaf convention (`128` vs. `127`) for `UPPProtocol`.

### 2. Phase 2 Wave 14 — 100% Pure Hardness, Crossing 200,000+ LOC! (4 New Modules, +11,406 LOC → 81 Submodules / 82 Files, 202,912 LOC!)
All four Phase 2 Wave 14 modules —
[`AndreevShrinkageFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/AndreevShrinkageFloor.lean) (1,688 LOC, 3.34s on `mac`),
[`LiftingQueryCommFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/LiftingQueryCommFloor.lean) (1,073 LOC on `mac`),
[`InteractivePCPFloor.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/InteractivePCPFloor.lean) (2,056 LOC, 3.09s on `mac`), and
[`ConcreteCircuitPush5.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/ConcreteCircuitPush5.lean) (6,589 LOC on `mac`) —
compile with **0 errors, 0 warnings, 0 banned tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only** on `mac`.

#### Four Major Breakthroughs & Honest-Scope Gut-Checks

1. **Super-Quadratic Boolean Formulas — Subbotovskaya–Andreev `Ω(n^{5/2})` Shrinkage & Monotone `KW_f^+` (`AndreevShrinkageFloor.lean`):**
   - **Discovery:** Broke strictly past Wave 6's `n²` Khrapchenko quadratic formula ceiling by proving **Subbotovskaya's (1961) exact `p^{3/2}` random-restriction shrinkage lemma** (`subbotovskaya_iterated`), **Andreev's (1987) `Ω(N^{5/2} / ((log N)^{5/2} (log log N)^{3/2}))` super-quadratic De Morgan formula lower bound** (explicitly beating `N²` via `andreev_superquadratic_beats_n_sq`), exact **Monotone Karchmer–Wigderson (`KW_f^+`)** depth equivalence (`monotone_kw_exact_depth_iff`, giving `384 ≤ P.depth` on `k`-Clique via Razborov's monotone floor), AND concrete compressed `secp256k1` Andreev lookup strictly exceeding point-count squared (`secp256k1_andreev_beats_point_count_sq`)!
   - **Honest scope:** The `secp256k1` Andreev pullback evaluates a hard truth table at addresses formed by `r` independent block-sum discrete-log parities (`b < Secp256k1.n`); single-key `secp256k1` super-quadratic formula bounds remain open.

2. **Query-to-Communication Lifting — Sherstov's Pattern Matrix Theorem & `DISJ_N` `Ω(√N)` Randomized Floor (`LiftingQueryCommFloor.lean`):**
   - **Discovery:** Proved the exact partitioned Pattern Matrix Walsh–Fourier spectral norm (`patternMatrix_exact_norm`), Hahn–Banach dual-polynomial existence (`exists_dualPoly_of_approxDeg_ge`), **Sherstov's (2008/2011) Pattern Matrix Theorem** lifting approximate real degree `deg_ε(f) ≥ d` directly into generalized discrepancy, randomized communication (`sherstov_pattern_rand_comm_lower`), margin complexity, sign-rank, and `UPP`; exact `DISJ_N` deterministic (`≥ n`), exponential `N` vs `coN`, and **unconditional Razborov–Sherstov `⌊√⌊N / 1128⌋⌋ ≤ c + 3` public-coin randomized communication at `1/3` error**; AND concrete `secp256k1` pattern-matrix lifting (**`48 ≤ c`** at block width `65,536` for `isValidSecpXBool` for every error `< 1/6`, plus `(ε - 2δ) · (√b)^m ≤ 2^c` on `iterAdd`)!
   - **Honest scope:** `secp256k1PatternValid` lifts `isValidSecpXBool` through the partitioned pattern-matrix gadget (`256 × 65,536` bits), whereas lifting single-key ECDLP without a gadget remains open.

3. **Constant-Query Probabilistically Checkable Proofs — 4-Query ALMSS Hadamard PCP (`InteractivePCPFloor.lean`):**
   - **Discovery:** Formalized non-adaptive `PCPVerifier`, parallel repetition, `3-SAT` / arbitrary `CNF` / `Cslib` `BoolCircuit` → `QuadEqF2` NP reductions, `BLR` linearity + 2-query self-correction + 4-query Freivalds tensor-product test + 2-query QuadSat test, yielding the complete **4-Query ALMSS (1992) Hadamard PCP (`NP ⊆ PCP(poly(n), 4)`)** (`completeness = 1`, `soundness ≤ 79/80`; `224`-query parallel repetition `≤ 1/2`), bridged directly onto `3-SAT`, arbitrary `CNF`, `Cslib` `BoolCircuit` verifiers, and Bitcoin's `secp256k1` discrete-log verifiers & Paley/expander curve-sum CNFs!
   - **Honest scope:** The Hadamard PCP has exponential proof length `2^n + 2^{n²}` (ALMSS 1992 step 1); polynomial-length `PCP(O(log n), O(1))` (low-degree testing + proof composition / Dinur gap amplification) is a distinct future milestone.

4. **Concrete 256-Bit `secp256k1` Silicon Push #5 — Monster `+65`-Gate Full-`B_2` ECDLP Jump to `449 ≤ C.size` + `+10`-Gate Full-`B_2` / `+8`-Gate `U_2` Curve-Check Jump (`267` / `275`) (`ConcreteCircuitPush5.lean`):**
   - **Discovery:** Two simultaneous monster concrete silicon breakthroughs directly on Bitcoin's exact 256-bit `secp256k1`:
     - **Full-`B_2` `SolvesSecpExactB2` Smashed by `+65` Gates Straight From `384` to `449 ≤ C.size` (And `U_2` `SolvesSecpExact` Lifted From `443` to `449 ≤ binaryGateCount C ≤ C.size`!):** A pure-kernel `117`-point `all8` pair-output-coordinate verifier + `I_1A` partner isolation + integer dual multipliers `(2, 1, 2, 1, 2)` breaks full-16-gate `B_2` (even with unit-cost `XOR`/`XNOR`!) straight to **`449 ≤ C.size`**, and pulls back with zero polarity-materialization loss via `boolProgramToB2Acc` to beat Wave 13's `443`-gate `U_2` record on binary gates alone!
     - **Full-`B_2` `isValidSecpXBool` Smashed by `+10` Gates Straight From `257` to `267 ≤ C.size` (And `U_2` `isValidSecpXBool` Lifted by `+8` Gates From `267` to `275 ≤ C.size`!):** Proved wire-port top-variable elimination (`b2_restrict_top_eliminates_ge`: `k + S.size ≤ g`), tight base-case `HasQ23.b2_size_ge_n`, existential bounded-depth Schnorr `Q_{2,3}` (`HasExQ23DownTo 4` on `15` bits → `241 + (30 - 4) = 267 ≤ C.size` in full `B_2`, plus `8` Markov `.not` gates → **`275 ≤ C.size`** in `U_2`, with combined full-`B_2` profile `267 ≤ C.size ∧ 8 ≤ C.depth ∧ 14 ≤ C.nonlinearGateCount`)!
   - **Honest scope:** `449 ≤ C.size` for `SolvesSecpExact` counted only binary gates when pulled back into `U_2`; Wave 15 immediately broke BOTH the `2n` (`512`) and `3n` (`768`/`769`) barriers below!

---

## Phase 2 Wave 15 Discoveries (Pebbling & Time–Space, Minkowski/LLL/GLV Lattice, Small-Bias/LHL Extractors & Modular 3-File Concrete `secp256k1` Silicon Push #6: `512` `B_2`, `769` `U_2`, `17`-Deg ANF, `268`/`283` Curve-Check!)

1. **DAG Pebbling Games & Unrestricted Time–Space (`T · S`) Tradeoffs (`PebblingSpaceTimeFloor.lean`):**
   - **Discovery:** Proved exact complete-binary-tree black pebbling space (`h + 2` for `h ≥ 1`) with matching traces, pyramid `h + 1` floor, height-3 BW vs black separation (`4` vs `5`), **height-dependent BW binary-tree space floor `⌊h / 2⌋ + 1`** (`completeBinTree_bw_space_lower`), depth-robust checkpoint `(e + 1) d ≤ 2 T S`, **unrestricted adaptive `MultiOutputBP` Grigoriev–Borodin–Cook `T · S = Ω(m² log |B|)` via Cauchy nonsingular minors + compressed `secp256k1` Cauchy linear-combination corollary (`m² · 255 ≤ 6 T (S + log₂(T + 1) + 1)` for `2 ≤ m ≤ 2^{120}`)**, `TwoBlockScan` `m² ≤ 4 T S` on `secp256k1` distinctness, and superlinear pebbling time–space floors for logarithmic indegree (`orderedBlocksDAG`) and indegree 2 (`pyramid`).
   - **Honest scope:** Constant-indegree (degree-2) quadratic `T · S = Ω(N² / polylog N)` depth-robust DAG construction (Paul–Tarjan–Celoni / Valiant superconcentrator) remains open; the superlinear bounds proved here cover logarithmic indegree (`orderedBlocksDAG`) and indegree-2 pyramids.

2. **Geometry of Numbers, Minkowski, Exact `3/4`-LLL, Babai CVP & Concrete 2D `secp256k1` GLV Lattice (`LatticeHardnessFloor.lean`):**
   - **Discovery:** Proved Blichfeldt's & sharp Minkowski's First Theorem (`minkowski_first_theorem`), modular pigeonhole, `SIS`–`SVP` equivalence, Gram–Schmidt + **exact `3/4`-LLL `2^{(n-1)/2}` SVP approximation, Hermite bound, strict Lovász potential decrease & polynomial swap count (`lll_swap_count_polynomial`)**, Babai nearest-plane CVP (`babai_lll_cvp`, `babai_exact_decoding`), half-minimum-distance uniqueness / uniform additive-mask invariance, AND **concrete 2D `secp256k1` GLV scalar lattice** (`euclid_basis`, `basis_det`, `vectors_lll`, and **`|k₁|, |k₂| < 2^{128}` for every scalar `k : ZMod n`** via Babai rounding, `secp256k1_glv_babai_decomposition`).
   - **Honest scope:** On the GLV basis itself, the second basis vector satisfies `2^{128} < a₂ < 2^{129}` while Babai rounding achieves `|k₁|, |k₂| < 2^{128}` for every scalar; the multi-signature `(d + 1) × (d + 1)` Boneh–Venkatesan biased-nonce `secp256k1` HNP lattice embedding is now **CLOSED below** in `SecpHNPLattice.lean`!

3. **`ε`-Biased Spaces, `k`-Wise Independence & Leftover Hash Extractors (`SmallBiasExtractorFloor.lean`):**
   - **Discovery:** Proved Vazirani's XOR Lemma, exact `k`-wise independence (`↔` zero low-weight Fourier bias + Lagrange polynomial construction over `𝔽_q` / `GF(2^r)`), **explicit `AGHP` (1992) `ε`-biased sample spaces** + Alon's `k`-th symmetric-tensor Welch lower bound, min-entropy `≤` Shannon entropy (`SubmodularEntropyFloor`), **Leftover Hash Lemma** (2-universal hashing → strong extractors + seedless impossibility), and concrete `secp256k1` floors (`2⁻¹²⁸`-biased 256-bit `secp256k1_aghp_small_bias_256`, `> 255`-bit pubkey / `> 254`-bit `x`-coordinate min-entropy, explicit `128`-bit extraction at `TV < 2⁻⁶³`, GL 1-bit extraction at `TV < 2⁻¹²⁸`, and unconditional seedless-extractor impossibility at `TV = 1/2`).
   - **Honest scope:** Covers seeded extraction via 2-universal families (LHL) and `AGHP` small-bias spaces; Trevisan's seed-optimal extractor and seeded condensers remain open future milestones.

4. **Concrete 256-Bit `secp256k1` Silicon Push #6 — Modular 3-File Split Smashing EVERY Record (`ConcreteCircuitPush6.lean`, `NearP16Cert.lean`, `CurveCheckPush6.lean`):**
   - **Discovery:** Split into three independently cached `.olean` modules for fast parallel builds across cores, breaking EVERY major concrete 256-bit `secp256k1` circuit lower bound:
     - **Breaking `2n` in Full `B_2` (`512 ≤ C.size`, `+63` Gates) AND Breaking `3n` in Raw `U_2` (`768 ≤ binaryGateCount C`, `1 ≤ notGateCount C`, `769 ≤ C.size`, `+320` Gates!) (`ConcreteCircuitPush6.lean`):** The information-theoretic `I_2`-output bottleneck cut `(C1')` sharpens `(C1)` from `2 * I_2` to `1 * I_2`, collapsing `1*(C1') + 1*(C2) + 1*(C5)` identically to **`512 ≤ C.size`** in full 16-gate `B_2` (`secp256k1_exact_b2_size_ge_512`). Because `boolProgramToB2Acc` + `b2SimplifyProgramOv` preserve all-AND-type gates (`A_out = O`), `(C1') + (C5)` jumps straight to **`768 ≤ binaryGateCount C`** (`secp256k1_exact_u2_binaryGateCount_ge_768`, and `768 ≤ C.size` for zero-linear `B_2`!). Finally, the concrete `y = 48` point + its two GLV conjugates (`48 ≤_bit p - 48`) + exact 2D GLV lattice classification in `(0, 2^256 - n)²` (only two lattice points `(1, 0)` and `(1, 1)`, both failing `BitLe256` AND having odd `m₂`) prove the **first unconditional `1 ≤ notGateCount C`** on exact 256-bit `secp256k1` ECDLP (`secp256k1_exact_u2_notGateCount_ge_1`), stacking to **`769 ≤ C.size`**!
     - **Cached `64,559`-Point Near-`p` Table & Degree-`17` ANF / Exact Real / `16`-Nonlinear Breakthrough (`NearP16Cert.lean`):** Certifies the unified `64,559`-point near-`p` exact truth table `tt16NearPValP6` across 8 cubic finite-difference root blocks and proves on the 17-dim subcube `{0..15, 32}`: **`17 ≤ deg_{𝔽₂}(isValidSecpXBool)`**, **`17 ≤ exactRealDeg isValidSecpXBool`**, and **`16 ≤ C.nonlinearGateCount`** in full `B_2` (`+2` across the board!).
     - **Full-`B_2` `268 ≤ C.size` (`+1`) & Monster `U_2` `275 ≤ binaryGateCount C` / `283 ≤ C.size` (`+8`) on `isValidSecpXBool` (`CurveCheckPush6.lean`):** Generalized arbitrary-constant top-`k` wire-port elimination (`b2_restrict_top_const_eliminates_ge`) + 16-bit `HasExQ23DownTo 4` lifts full-`B_2` curve-check to **`268 ≤ C.size`**, AND all-AND `3n - 2r - 1` elimination (`HasQ23.u2_allAnd_size_ge_n_add_one` + `u2_allAnd_size_ge_of_hasU2ElimTo`) certified at `r = 5` on 15-bit `tt15NearPLoP6` via bit-parallel DP lifts raw `U_2` curve-check by **`+8` gates to `275 ≤ binaryGateCount C` / `283 ≤ C.size`** (with combined full-`B_2` profile v3: `268 ≤ C.size ∧ 8 ≤ C.depth ∧ 16 ≤ C.nonlinearGateCount`)!
   - **Honest scope:** All bounds are 100% unconditional on exact `SolvesSecpExact` / `SolvesSecpExactB2` and `isValidSecpXBool`; wiring Adleman `50% → 100%` constructively inside `Cslib` `BoolCircuit` is now closed below in the Step 2 Rim-Protection Wave!

---

## Rim-Protection & Caveat-Paydown Wave Discoveries (Constructive `Cslib` Adleman Wiring, Unrestricted All-256-Bit Deg-6 PTF Kill, General-DAG `EF` vs Resolution, Concrete `secp256k1` HNP Lattice & `lake exe axioms`!)

1. **Constructive `Cslib` `BoolCircuit` Adleman `50% → 100%` Derandomization & Verified `secp256k1` Arithmetic Library (`RandomSelfRedCircuit.lean` — `MAP.md` Caveat CLOSED!):**
   - **Discovery:** Built a complete verified `Cslib` De Morgan fan-in-2 `BoolCircuit` arithmetic & elliptic-curve library (`addModP` `7,696`g, `subModP` `11,281`g, `mulModP` `4,268,288`g, Fermat `invModP` `2,185,363,712`g, `subModN` `16,161`g, exact affine `ecAddCircuit` `< 2^32`g sharing one `invModP`, fixed-base `scalarMulGCircuit` `< 2^40`g, and `secpVerifyCircuit` `< 2^40`g). Constructively wired `RandomSelfRed.secp256k1_adleman_derandomization` into a single exact `SolvesSecpExact C'` circuit (`secp256k1_adleman_exact_circuit`) with explicit concrete overhead **`C'.size ≤ 256 * C.size + 144,910,373,349,889` (`< 2^48` gates)**, plus general `pNum / pDen` probability amplification (`secp256k1_adleman_exact_circuit_of_any_prob`) and contrapositive floor transfers (`exactFloor_rules_out_small_half`)!
   - **Honest scope:** Because `adlemanOverhead < 2^48` dominates sub-linear gate floors (`769`), this overhead matters asymptotically / for super-`2^48` hardness targets (`2^85`/`2^128`), cleanly eliminating the existential wiring caveat in `MAP.md`.

2. **Unrestricted All-256-Bit Degree-6 `PTF` Kill, Multi-Error, Approx-Deg `≥ 7`, Quantum `≥ 4` & Sherstov `≥ 56` Bits (`PTFDeg6All256Push.lean` — `NOTES.md:842` Caveat CLOSED!):**
   - **Discovery:** Reusing our already-cached `NearP16Cert.tt16NearPValP6` (ZERO new EC root certificates!), proved the general exact-integer Walsh–Hadamard high-degree orthogonal projection theorem (`fwht_high_projection_orthogonal`) and verified packed integer dual witnesses across **all 3 disjoint in-field 14-bit cubes** (`offset = 0, 16384, 32768`, 100% `< Secp256k1.p`). This unconditionally kills **ALL `377,519,940,289`** unrestricted degree-`≤ 6` monomials (`∑_{k≤6} C(256, k)`) over BOTH `ℤ` and `ℝ` (both all-256-bit and in-field-only `< p`), proving **`ptf_degree ≥ 7`** and **`≥ 3` distinct in-field errors** (`deg6_PTF_errors_ge_3`, `deg6_realPTF_errors_ge_3`) — AND simultaneously lifts unrestricted **`approxRealDeg ≥ 7`** for EVERY error `ε < 1/2`, bounded-error **quantum query complexity `≥ 4`** (`quantum_query_ge_4`), and the width-`65,536` Sherstov lifted communication floor from `48` to **`56` bits** (`secp256k1_pattern_width_65536_comm_ge_56`)!
   - **Honest scope:** Unrestricted all-256-bit degree-`≤ 7` PTFs (`∑_{k≤7} C(256, k) = 13,539,405,732,289 ≈ 1.35 × 10¹³` monomials) are **NOW CLOSED below** in `PTFDeg7All256Push.lean` (`ptf_degree ≥ 8`, `approxRealDeg ≥ 8`, Sherstov `≥ 64` bits)!

3. **Cook Extended Frege Refutation of `binaryPHP` Exponentially Beating General-DAG Resolution (`EFCookDagSeparation.lean` — `NOTES.md:901` Caveat CLOSED!):**
   - **Discovery:** Built a heap-ordered binary prefix-tree `EF` reduction compiling `binaryPHP r` into `PHP (2^r)` inside `EF` (`binTreeExt r`) and composed directly onto `ResKAndFregeFloor.php_ef_poly_size (2^r)` to prove `p.size ≤ 12200 * (2^r + 1)^4` (`≤ 24400 * ((binaryPHP r).card + 1)^2`), paired with `ResolutionProofFloor.binaryPHP_dag_size_lower` (`2^(2^r / (64 * r)) ≤ q.size`) + non-vacuity witness (`Nonempty (ResProof (binaryPHP r))`). Proves sharp concrete crossover at `r ≥ 17` (`p.size < q.size`) and full super-polynomial dominance (`∀ d, ∃ r₀, ∀ r ≥ r₀, p.size ^ d < q.size`) over **general-DAG** Resolution!
   - **Honest scope:** Separates `EF` from general-DAG Resolution on `binaryPHP r`; super-polynomial lower bounds against `Frege` or `EF` themselves remain famously open.

4. **Boneh–Venkatesan `(d + 1) × (d + 1)` Biased-Nonce `secp256k1` HNP Lattice & Nonce-Uniformity Security Proof (`SecpHNPLattice.lean` — Wave 15 #2 Caveat CLOSED!):**
   - **Discovery:** Formalized linear ECDSA→HNP reduction, equal-nonce algebraic uniqueness, the exact `(d + 1) × (d + 1)` Boneh–Venkatesan basis `hnpBasis` (`det = q^(d - 1) * B`) and integer-scaled `hnpIntBasis` (`IntegralGram` + polynomial `3/4`-LLL swap bound), proactively handling the norm-`B` period vector `(0, …, 0, B)` via BOTH mod-`q` separation `λ₁^(mod q)` on `hnpLattice` AND the period-free `d`-dim projected `hnpModLattice` wired directly into `LatticeHardnessFloor` (`unique_closest_of_lt_half`, `babai_exact_decoding`, `babai_lll_cvp`). Proved exact finite-cardinal union bounds instantiated concretely on `Secp256k1.n` (`< 2^-124` for 128-bit bias / 3 samples, `< 2^-23` for 8-bit / 40 samples, `< 2^-43` for 4-bit / 100 samples, plus explicit non-vacuity witness `secp256k1_hnp_nonvacuous_lll_separation`)!
   - **Honest scope:** Formalizes the pure mathematical Boneh–Venkatesan HNP lattice geometry and uniqueness/Babai-LLL conditions justifying uniform (RFC 6979) nonces on `secp256k1`.

5. **Permanent Whole-Repo Kernel-Hygiene & `import all` Axiom Executable (`scripts/Axioms.lean` / `lake exe axioms`):**
   - **Discovery:** Built a zero-`sorry`, zero-`partial`, zero-`unsafe` standalone Lean 4 CLI executable wired into `lakefile.toml` (`lake exe axioms`) that dynamically discovers all `RhoFloor` modules, loads every `.olean.private` with `importAll := true`, walks the true kernel constant dependency graph across **all ~32,500+ public & private declarations**, and runs a comment-aware banned-token scan across the entire ~27 MB Lean source tree in ~6 seconds native!

---

## Mode 4 Discoveries — The Coordination & Inversion Siege (Push #7: `513` `B_2` / `781` `U_2` / Depth `3` & `4`!, `13.54T`-Monomial Deg-7 PTF Kill, Circuit Kolmogorov `K_s` / Rate-Distortion / `MCSP`, & Zero-Knowledge Sigma / DLEQ / Pedersen!)

1. **Multi-Output Coordination-Core Silicon Push #7 on Exact 256-Bit `secp256k1` ECDLP (`ConcreteCircuitPush7.lean`):**
   - **Discovery:** Pure-kernel 4-variable certificates verifying **`182.05 billion` unordered (`955.64 billion` ordered)** patterns (`(k_j, x_a, x_b, x_c)` = `91.09B` unord / `546.54B` ord, `(k_{j₁}, k_{j₂}, x_a, x_b)` = `68.32B` unord / `273.27B` ord, `(k_{j₁}, k_{j₂}, k_{j₃}, x_a)` = `22.64B` unord / `135.83B` ord) + up to 10-output full coverage (`secp256k1_exact_all_k_outputs`), combined with the exact star-forest identity (`star_exact_card_p7`: `|P_NN| = |A_NN| + K₁ + K₂`) and a 100% pure-`ℕ` deficit budget (`R₁ + K₁ + K₂ + E₀ ≤ 11`, ruling out all `1,365` tuples with max sum `251 < 256`!), unconditionally smash EVERY concrete 256-bit `secp256k1` ECDLP record from Push #6:
     - **Depth breakthroughs across ALL 256 output bits:** **full-`B_2` `3 ≤ C.outputDepths j`** (`secp256k1_exact_b2_every_output_depth_ge_3`, `+1` depth!) AND **zero-linear `B_2` / raw `Cslib` `U_2` `4 ≤ C.outputDepths j`** (`secp256k1_exact_u2_every_output_depth_ge_4`, `+1` depth!)!
     - **Breaking strictly past `2n = 512` in full 16-gate `B_2`:** **`513 ≤ C.size`** (`secp256k1_exact_b2_size_ge_513`, `+1` past `2n`!)!
     - **Breaking `+12` gates past `3n` in raw `U_2`:** **`780 ≤ binaryGateCount C`** (`secp256k1_exact_u2_binaryGateCount_ge_780`, plus `780 ≤ C.size` in zero-linear `B_2`) and **`781 ≤ C.size`** (`secp256k1_exact_u2_size_ge_781`)!
   - **Honest scope:** All bounds are 100% unconditional on raw unrestricted circuits; breaking superlinearly past `3.1n`/`5n` remains the open circuit-complexity frontier.

2. **Circuit Kolmogorov Complexity (`K_s`), Rate-Distortion Decompression, Constructive `Cslib` OWF & `MCSP` Meta-Complexity (`MetaComplexityOWFFloor.lean`):**
   - **Discovery:** Unifies information-theoretic compression (`Compression.lean`), Shannon entropy (`SubmodularEntropyFloor.lean`), constructive `Cslib` One-Way Functions (`RandomSelfRedCircuit.scalarMulGCircuit`), Goldreich–Levin (`HardnessRandomnessFloor.lean`), and modern Meta-Complexity (`K_s` / `MCSP`) directly on `secp256k1`: proves counting incompressibility (`circuitK_incompressible_fraction`, `secp256k1_keys_circuitK_incompressible`) & `secp256k1_lookup_table_size_floor`; contrasts information-theoretic losslessness (`H(k | k·G) = 0`) against Hamming-ball rate-distortion decompression floors (`secp256k1_rate_distortion_decompression_floor`) & lossy-decompressor collapse into GL/exact recovery (`secp256k1_hamming_ball_circuit_recovery`, `secp256k1_lossy_decompressor_breaks_gl`); proves `secp256k1_owf_iff_conditional_decompression_hard` on verified `scalarMulGCircuit` (`< 2^40`g); proves universal bit-indexed `MCSP` (`IsCircuitCompressibleAt`) hardness for stretching bit-indexed PRGs (`prg_security_implies_mcsp_hard`); AND builds concrete `secp256k1GLPRGCircuit` (`< 2^40`g) proving any small `Cslib` fixed-generator `IsPRGCompressible` decider breaks `secp256k1` ECDLP (`secp256k1_mcsp_breaks_ecdlp_gl_prg`, `secp256k1_exact_mcsp_builds_exact_ecdlp_circuit`)!
   - **Honest scope:** Proves the unconditional `OWF/PRG → average-case K_s/MCSP hardness` direction directly on `Cslib` `BoolCircuit` (using fixed-generator `IsPRGCompressible` on single-shot 770-bit `secp256k1GLPRGCircuit` and universal `IsCircuitCompressibleAt` for stretching bit-indexed PRGs; the converse Liu–Pass 2020 `average-case K^t hard ⇒ OWF exists` applies to uniform polynomial-time Turing-machine `K^t`).

3. **Zero-Knowledge Sigma Protocols, CDS `OR`-Proofs, Chaum–Pedersen DLEQ & Pedersen Commitments (`ZeroKnowledgeSigmaFloor.lean`):**
   - **Discovery:** Formalized the complete general 3-move `SigmaProtocol` framework (`IsComplete`, `HasSpecialSoundness`, exact `TV = 0` `IsPerfectHVZK`, rewinding knowledge extraction `ε(ε - 1/|Chal|)`, `k`-fold parallel repetition, `sigmaAND`, and Cramer–Damgård–Schoenmakers `sigmaOR` with exact `TV = 0` Witness Indistinguishability), instantiated unconditionally on Bitcoin's `Secp256k1.Subgroup`: Schnorr ID + 1-of-2 ring proof (`< 2⁻²⁵⁵`), Chaum–Pedersen DLEQ (`< 2⁻²⁵⁵`, proving two public keys hide the exact same secret scalar `k` without revealing `k`), AND Pedersen commitments (exact `TV = 0` perfect hiding + `mutualInfo = 0` bits, exact bidirectional ECDLP computational binding, Confidential Transactions homomorphic balance, and Okamoto opening Sigma protocol)!
   - **Honest scope:** Covers interactive 3-move honest-verifier zero-knowledge (`HVZK`) and witness indistinguishability (`WI`) in the standard model; non-interactive Fiat–Shamir ROM signatures are already formalized in `ProtocolBIP340` / `MultiSigTaproot` / `TaprootTweakAndFrost`.

4. **Unrestricted All-256-Bit Degree-7 `PTF` Kill (`13.54` Trillion Monomials!), Approx-Deg `≥ 8` & Sherstov `≥ 64` Bits (`Low16Cert.lean`, `PTFDeg7All256Push.lean`):**
   - **Discovery:** Independently cached `65,536`-point 100%-in-field truth table `Low16Cert.tt16LowVal` on `[0..65535]` (`22.8s` build) paired with an exact-integer WHT high-degree orthogonal dual (`max|u| = 32`, `min(s·w) = 31,958`, `25.3s` build!) unconditionally killing **ALL `13,539,405,732,289`** unrestricted degree-`≤ 7` squarefree monomials (`∑_{k≤7} C(256, k)`) over BOTH `ℤ` and `ℝ` (both all-256-bit and `< p`), proving **`8 ≤ ptf_degree`**, **`8 ≤ approxRealDeg`** for EVERY `ε < 1/2`, and lifting the width-`65,536` Sherstov lifted communication floor from `56` → **`64` bits** (`secp256k1_pattern_width_65536_comm_ge_64`)!
   - **Honest scope:** Unrestricted all-256-bit degree-`≤ 8` PTFs (`423,203,101,008,289` monomials) are **NOW CLOSED below** in Wave 16 (`Low18Cert1..3` + `PTFDeg8All256Push`, mined in `1.56s` by `tools/rhofloor-miner`)!

---

## Wave 16 Discoveries — Rust Miner, Pencil-Sketch ↔ Eraser Loop, Grand Sketches (`Avoid` + Williams), Four Promoted Laws, `423T` Deg-8 PTF Kill, Push #8 (`Depth ≥ 5` / `516` `B_2` / `784` `U_2`) & `secp384k1` Curve Auditor!

1. **Zero-Dependency 32-Core Rust Witness, Eraser & Curve-Audit Engine (`tools/rhofloor-miner/`) & Quarantined Pencil-Sketch Lab (`sketches/`):**
   - **Discovery:** Built a pure-`std` 32-core Rust engine (`26/26` unit tests, `0` external crates, `0` warnings) powering both ultra-fast Lean certificate mining (`ptf-wht` `m=18, d=8` in `1.56s` with `max|u|=8`, stretch `m=20, d=9` in `3.23s`; `ec-setcover` 5-var/XOR-4-var trees; `dag-sweep` diagnosing the exact `Z_4 ≤ E_0(E_0 - 1)` local gate-elim wall!) AND a disciplined **Pencil Sketch (`sketches/01..06`) → Empirical Eraser Test (`toy-eraser`, `padic-eraser`, `shadow-eraser`) → Lean Promotion** loop!
   - **Fast Erasures That Saved Weeks:** Erased Boolean bit-cut Sketch 01 (head-to-head `b = 9, n = 397` proved Smart-attackable anomalous `n = p` is 100% indistinguishable from prime-order `n ≠ p` in Boolean WHT/bit-cuts!), erased raw `𝔽₂` tensor flattening rank Sketch 03B, disproved naive `(‖M‖_*/‖M‖_F)² ≤ psdRank`, and erased signed-orbit hitting-set compression Sketch 04B (discovering exact closed-form `b² + b + 3` anti-compression from `f(-P) = 1 ⊕ f(P)`!). Promoted all 4 surviving/revised laws (`02`, `03A`, `05`, `06`) straight into Lean 4 below.

2. **Rust-Mined `423.20T`-Monomial Degree-8 PTF Kill (`Low18Cert1..3`, `PTFDeg8All256Push.lean`) & `92.77T`-Constraint 5-Var Silicon Push #8 (`Push8Cert*`, `ConcreteCircuitPush8.lean`):**
   - **Discovery:** Three parallel-cached 65,536-point `< p` slices + `max|u| = 8` WHT dual kill ALL **`423,203,101,008,289`** unrestricted degree-`≤ 8` monomials over `ℤ` & `ℝ` (`ptf_degree ≥ 9`, `approxRealDeg ≥ 9` for every `ε < 1/2`, **`quantum_query ≥ 5`**, Sherstov width-`65,536` communication **`≥ 72` bits**!). Meanwhile `20` cached `Push8Cert*` workers + `ConcreteCircuitPush8` (`4,774` decls clean) verify `92.77T` 5-var/XOR-4-var constraints + 800-point `GF(2)` dual orthogonality to push exact `secp256k1` ECDLP unconditionally to **raw `U_2` & zero-linear `B_2` depth `≥ 5`** on EVERY output bit, **full `B_2` AND/OR-root depth `≥ 4`**, **full `B_2` `516 ≤ C.size` (`2n + 4`)**, and **raw `U_2` `783 ≤ binaryGateCount C` / `784 ≤ C.size`**!

3. **Symbolic Complexity & Non-Natural Grand Sketches (`DerandomizationBPPFloor`, `RazborovPichUnprovabilityFloor`, `RangeAvoidanceDeepFloor`, `WilliamsAlgorithmicFloor`):**
   - **Discovery:** Formalized `BPP ⊆ P/poly`, `BPP ⊆ Σ₂ ∩ Π₂`, Valiant–Vazirani, Babai `MAM → AM`, & `secp256k1` `DLEQ ∈ AM ∩ coAM` (`DerandomizationBPPFloor`); Razborov (1995) / Krajíček (1997) / Krajíček–Pich proof-complexity unprovability, general non-monotone Resolution Boolean interpolation (`≤ 4 · π.size`), Cook–Reckhow, & strict `Resolution <_{exp} EF` (`RazborovPichUnprovabilityFloor`); Korten binary-tree & single-bit-chain stretch amplification, `dWPHP` Tseitin CNF, Valiant `(N/4, N²/16)` `𝔽₂` matrix rigidity & Erdős Ramsey from `Avoid`, & `secp256k1` sparse-image / algebraic-skeleton avoidance (`RangeAvoidanceDeepFloor`); and Ryan Williams's `#SAT`/`CAPP` → lower-bound transfer, Easy-Witness contradiction, constructive `#SAT`/`CAPP` diagonalizers, division-free ring **Polynomial-Bending Dial Extrapolation**, & formal Natural-Proofs bypass (`WilliamsAlgorithmicFloor`)!

4. **Four Promoted Pencil-Sketch Laws (`EquivariantCutFloor`, `BatchCurveTensorFloor`, `PadicTwoClockFloor`, `ShadowDimensionFloor`):**
   - **Discovery:**
     - **Sketch 02 (`EquivariantCutFloor`):** Prime vs. smooth homomorphic cut dichotomy (`I = log₂ q > 0` vs `I = 0` for `≤ 255`-bit cuts on `secp256k1`), zero-defect coset collapse + sharp Boolean Cauchy–Davenport defect floor `n + min(a, n - a) - 2`, odd-function triple-sum cancellation, and constructive `BoolCircuit 513 1 → BoolCircuit 513 3` GLV triple compiler.
     - **Sketch 03A (`BatchCurveTensorFloor`):** Sharp transitivity of `(k, P) ↦ k • P`, exact `y`-sign routing identity (`0` on `x`, `1` on `y mod 2`), half-rank erasure certificate, full `N!`-permutation universality of batch variable-base `secp256k1` scalar mul (`N ≤ 2^120`), and unconditional superlinear `N · (c √(log N))` trivalent bit-tensor routing floors via `BitTensorGauge` (with honest `r = 1` vs `r = N` scope dichotomy).
     - **Sketch 05 (`PadicTwoClockFloor`):** Schur–Zassenhaus `Ext¹ = 0` splitting across every `ℤ/p^rℤ` when `gcd(p, n) = 1` vs. Smart's 100% one-clock collapse at `n = p` (+ Deuring `j = 0` CM canonical-lift exception), exact Weierstrass formal-group additivity mod `p²`, and `Secp256k1.Subgroup` instantiation.
     - **Sketch 06 (`ShadowDimensionFloor`):** Classical `nonnegRank` vs. quantum interference `psdRank` hierarchy, Yannakakis fooling-set & spectral 1-rectangle LP engines, Kaibel–Weltge exponential `nonnegRank ≥ (3/2)^b` vs. linear `psdRank ≤ b + 1` separation, exact `4 × 4` refutation + repaired nuclear/Frobenius PSD bound, and unconditional **`2^127 ≤ r` / `2^254 ≤ r`** (`secp256k1`) and **`2^191 ≤ r` / `2^382 ≤ r`** (`secp384k1`) classical LP shadow floors via `ForsterSignRankFloor`!

5. **Immediate Bitcoin Value — `secp256k1` vs. `callebtc/secp384k1` vs. `Roasbeef/secp384k1` Audit & Lean Closure (`Secp384k1CurveFloor.lean`, `sketches/secp384k1-audit.md`, `sketches/share-secp384k1/`):**
   - **Discovery:** Closed cofactor `h = 1` across ALL FOUR `n < p` 384-bit proposals directly via `HasseProof.hasse_bound_j0` (eliminating the `2^384 - 2^192 - c` workaround!), proved the `h₃ = 3` twist minimum, wired `+64 b`/`+128 b` jumps directly into `VCVio` Shoup/GLV-6/AI-GGM/Schnorr, AND **caught & kernel-certified real cryptographic weaknesses**: `callebtc/secp384k1`'s `-62.86 b` Cheon `n - 1` cliff (`2^125 < d`, `cheonCost < 2^130`) & `-52.49 b` `n + 1` cliff + `Roasbeef Lean-Cert`'s `< 120.33 b` sextic twist $E_1$ (contrasted against `Roasbeef Twist-Opt b=11`'s completely-factored `> 2^186` Cheon floor — a `> 2^56×` machine-checked separation — and packaged with a 0.6s standalone Python verifier in `sketches/share-secp384k1/`!).
   - **Honest scope:** 384-bit primality of `p` and `n` is carried as explicit `Fact p.Prime` / `Fact n.Prime` hypotheses in `Secp384k1CurveFloor` (rather than in-kernel ECPP), and Cheon applies to static-DH / auxiliary-input / $d$-SDH protocols rather than plain BIP-340 Schnorr signing.
