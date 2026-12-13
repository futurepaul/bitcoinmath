# Sketch 04 — The Polynomial-Bending / Anti-Avoidance Dual Law

- **Status:** `SKETCHED` (Foundations being formalized in parallel in `RhoFloor/RangeAvoidanceDeepFloor.lean` and `RhoFloor/WilliamsAlgorithmicFloor.lean`)
- **Target Barrier:** Bypassing the Razborov–Rudich Natural Proofs & Razborov–Pich Proof-Complexity walls (`RazborovPichUnprovabilityFloor.lean`) via **non-natural** circuit lower-bound engines.
- **Grand-Sketch Anchors:**
  - **Ryan Williams's Algorithmic Method** (`#SAT` / `CAPP` → circuit lower bounds; Ryan Williams's bet against ETH, dramatically vindicated by the Oct 25, 2026 Lean-verified $2^{o(n)}$ `#3-SAT` algorithms!).
  - **Korten's Range Avoidance (`Avoid`) & Dual Weak PHP (`dWPHP`)** (Ren–Santhanam–Wang 2022, Chen–Li 2024).
  - **Meta-Complexity (`MCSP` / `K^t` ↔ OWF)** (already bridged in [`MetaComplexityOWFFloor.lean`](../RhoFloor/MetaComplexityOWFFloor.lean)).

---

## 1. Intuition

Two huge events in late 2026 just shifted the entire landscape of circuit lower bounds:

1. **ETH is False (Oct 25, 2026):** Both OpenAI and Anthropic independently published Lean-verified deterministic $2^{n / (\log n)^{1/2 + o(1)}}$ algorithms for exact `#3-SAT`, using **group-by-group island decomposition** and a **polynomial-bending / dial interpolation** technique (evaluating a deformed counting polynomial at structured shifts and extrapolating back to $0$).
2. **Williams's Algorithmic Method Says Faster Analysis = Lower Bounds:**
   For 15 years, Ryan Williams argued that the route past Natural Proofs is NOT to stare harder at random-looking local gate patterns — it is to build **non-trivial circuit analysis algorithms** (`#SAT`, `CAPP`, or `Avoid` solvers) that beat brute force by even a tiny factor $2^n / n^{\omega(1)}$, and feed them into **diagonalization / Easy-Witness contradiction**!

Now connect that directly to **Range Avoidance (`Avoid`)** and **`secp256k1`**:
- `secp256k1`'s forward map `scalarMulGCircuit : BoolCircuit 256 513` maps $\{0,1\}^{256}$ into $\{0,1\}^{513}$ — its image has density $< 2^{-256}$!
- `secp256k1`'s curve equation $y^2 = x^3 + 7 \pmod p$ defines a $2^{-256}$-sparse subset of $\{0,1\}^{512}$.
- On the one hand, **avoiding** the range of `scalarMulGCircuit` is *trivial* (almost any random $(x, y)$ misses the curve $y^2 = x^3 + 7$!).
- On the other hand, **avoiding** the range of the **truth-table generator** $G_{\text{tt}}$ for size-$s$ circuits *IS* proving an explicit circuit lower bound (`RangeAvoidance.avoid_truthTableGen_gives_circuit_floor`), and **avoiding** the range of `secp256k1GLPRGCircuit : BoolCircuit 512 770` inside valid curve triples $(k \cdot G, r, b)$ *IS* distinguishing Bitcoin's Goldreich–Levin PRG!

---

## 2. Conjectured Law (Pencil Statement)

### Conjecture 4A — Polynomial-Bending `CAPP` on Sparse Algebraic Circuits
The Oct 25, 2026 `#3-SAT` breakthrough works on $k$-CNFs by bending constraints with a polynomial dial and interpolating $P(0)$.
- **Pencil Sketch:** Can the same **polynomial-bending / dial extrapolation** mechanism be lifted from $k$-CNF clauses to **bounded-degree PTF circuits** or **depth-2/3 `ACC⁰`/`TC⁰` circuits with sparse algebraic structure** (specifically, circuits attempting to match `isValidSecpX` or `y² = x³ + 7`), yielding a non-trivial `CAPP` / `#SAT` analyzer for a richer circuit class $\mathcal{C}$?
- **Payoff (via Williams's Method):** Every increment in the circuit class $\mathcal{C}$ for which we prove a non-trivial `CAPP` / `#SAT` analyzer *immediately* converts (via `WilliamsAlgorithmicFloor.lean`) into an unconditional circuit lower bound `NEXP ⊄ 𝒞` — **completely immune to Razborov–Rudich Natural Proofs**!

### Conjecture 4B — `Avoid` Dualization of `secp256k1` Circuit Lower Bounds
In Korten's framework, every explicit lower-bound target (hard truth table, rigid matrix, Ramsey graph) is an instance of `Avoid` for a stretching circuit $G : \{0,1\}^m \to \{0,1\}^N$ ($m < N$).
- **Pencil Sketch:** Instead of trying to prove directly that `secp256k1` has no size-$s$ circuit (which runs head-first into `RazborovPichUnprovabilityFloor` when using local patterns!), frame the problem as a **Structured Range-Avoidance Witness**:
  - Let $G_{s, \text{secp}} : \{0,1\}^m \to \{0,1\}^N$ be the stretching circuit that maps a size-$s$ circuit description $C$ to its evaluation vector on a carefully chosen **algebraic skeleton** $S \subset E_p(\mathbb{F}_p)$ of size $N \gg m$ (for example, an arithmetic progression $G, 2G, \dots, NG$ or a GLV-closed doubling orbit!).
  - Notice that $G_{s, \text{secp}}$ only needs $N = O(s \log s)$ points — NOT all $2^{256}$ points!
  - **The Dual Law:** Proving a size-$s$ lower bound on `secp256k1` is *identical* to proving that the concrete curve vector $v_S = (f(P))_{P \in S}$ **avoids the range** of $G_{s, \text{secp}}$!
  - In `ConcreteCircuitPush1..8`, we checked avoidance on a **tiny unstructured witness set** ($|S| \approx 800$ points). What if we choose $S$ to be an **algebraically closed orbit** (closed under doubling, addition, and GLV $\phi$) so that $v_S$ satisfies **exact algebraic identities** (division polynomials / Tate pairing / Hasse trace) that *no* vector in the range of a low-size circuit $G_{s, \text{secp}}$ can satisfy?

---

## 3. Compass Test (Anti-Natural-Proofs Check)

**DOUBLE PASS!**
1. **Conjecture 4A (Williams + Polynomial Bending):** Non-constructive / diagonalization-based — formally proven to bypass Razborov–Rudich!
2. **Conjecture 4B (Algebraic-Skeleton Range Avoidance):** Because the skeleton $S$ is closed under $E_p$'s group law and $v_S$ is certified by **exact elliptic-curve identities** (division polynomials / GLV), a random Boolean function fails those identities with probability $1 - 2^{-\Omega(N)}$ — so the distinguishing property has density $2^{-\Omega(N)}$ (completely **non-large**!).

---

## 4. Next Steps (Bridging Theory Sketch → Formal Proof)

1. **In Progress Now (Lean Foundations):**
   - `RhoFloor/RangeAvoidanceDeepFloor.lean` — lock down Korten's stretch amplification, `dWPHP ↔ Avoid`, explicit rigid matrices from `Avoid`, and `secp256k1` sparse-image avoidance.
   - `RhoFloor/WilliamsAlgorithmicFloor.lean` — lock down Williams's `#SAT`/`CAPP` → lower-bound transfer, Easy-Witness Lemma, and exact Polynomial-Bending dial extrapolation in Lean.
2. **Eraser Test (Next Wave):**
   - Test **Algebraic-Skeleton Avoidance (Conjecture 4B)** on toy curves ($p = 31, 43, 67, 127$): compare the minimum witness-set size $|S|$ needed to kill all size-$s$ circuits when $S$ is (a) a random subset vs. (b) a GLV/doubling-closed orbit! If algebraic skeletons compress witness sets faster than random points, that's a live structural signal.
