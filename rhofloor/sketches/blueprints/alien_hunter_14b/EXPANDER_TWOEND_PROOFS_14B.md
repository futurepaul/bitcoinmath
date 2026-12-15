# Alien Hunter #14B — Complete Proofs & Obstructions: Expander `Cluster-VGRN`, Track 82 Asymmetric Phase Diagram & `2N + 10⌊N/512⌋ - 2` Record, & The `2.000×` Bijection `MC` Wall (`Theorems 14B-1A..3C`)

> **Verification Companion:** Every cage and Ramanujan expander calculation (including Benson's 12-cage $\mathrm{GH}(2, 2)$ and bipartite $\mathrm{LPS}(5, 7)$), every single-cover `Cluster-VGRN` saturation check, the exact `146`-orbit Heawood `9/32` Shannon LP with its `14`-row exact-`Fraction` Farkas dual certificate and `150,000` Ingleton + `100,000` Kinser $I_5$ checks, the exact asymmetric `Separated(F, j, k)` phase diagram, all `75/75` decision-tree indicator circuits on $\mathbb{F}_2^6$, the existential $r = 3$ demolition of the `2.161 N` Moore wall, the `Plan n r k` coding ladder (Zyablov / Blokh–Zyablov / GV / MRRW1) and finite-$N$ certification of our drop-in `2N + 10⌊N/512⌋ - 2` uniform family, the universal $\deg(F^{-1}) \le s + 1$ & Track 61 `< 2s` algebraic verifications across `s = 1..500`, all `3,647` canonical and `84` shift-invariant $s$-AND bijections, and the synthetic non-tree $Q_4$-matching Track 51 contrast below is reproduced deterministically with zero external dependencies by [probe_alien14b.py](probe_alien14b.py) pinned strictly to CPU Core 3 (`taskset -c 3 python3 -W error -B probe_alien14b.py`, `15.93s`, exit `0`, zero warnings, `0 / 31` unused top-level `def`s). Executive debrief, full numerical tables, and Lean 4 formalization targets are in [ALIEN_HUNT_14B.md](ALIEN_HUNT_14B.md). Zero `.lean` files were edited.

---

## Section 1 — Probe 1 (Crack 2): High-Girth Expander `Cluster-VGRN`, Universal Saturation Ceiling, & The Exact `146`-Orbit Heawood `9/32` LP Audit

### 1.0 Network-Coding Model, Forcing, and `Cluster-VGRN`

Let $G = (V, E)$ be a finite simple connected undirected graph ($n = |V|$, $m_e = |E|$) with unit-capacity undirected edges, and let $I \subseteq \binom{V}{2}$ be a nonempty set of unordered demand pairs. Each demand $i = \{u_i, v_i\} \in I$ carries an independent message $M_i$ of entropy $B$ (split arbitrarily between $u_i \to v_i$ and $v_i \to u_i$ with $H(M_{u_i \to v_i}) + H(M_{v_i \to u_i}) = B$). A zero-error causal undirected network coding protocol of rate $B$ executes over $T$ rounds, generating undirected edge transcripts $W_e = (W_{e, \to}^{(1..T)}, W_{e, \leftarrow}^{(1..T)})$ satisfying $H(W_e) \le 1$ for every $e \in E$ (where every vertex's round-$t$ outgoing messages are deterministic functions of its own originating messages and its round-$< t$ incoming edge transcripts; for randomized zero-error codes, condition all entropies on the shared/local randomness $R$, preserving every Shannon inequality and $H(W_e \mid R) \le H(W_e) \le 1$ while reducing to deterministic functions of $M_I$).

For any vertex subset $S \subseteq V$, define:
- **Touched edges:** $E_{\mathrm{touch}}(S) := \{e \in E : e \cap S \ne \emptyset\}$;
- **Forced demands:** $\mathrm{Forced}(S) := \{\{u, v\} \in I : u \in S \text{ or } v \in S \text{ or } u, v \text{ lie in distinct connected components of } G \setminus S\}$;
- **Vertex-touching entropy functional:** $h(S) := H(W_{E_{\mathrm{touch}}(S)})$ (with $h(\emptyset) = 0$ and $h(V) = H(W_E)$).

Let the sparsest $0/1$ cut ratio be
$$\lambda_{\mathrm{cut}}(G, I) := \min_{\substack{\emptyset \subsetneq S \subsetneq V \\ \mathrm{Cut}_I(S) \ne \emptyset}} \frac{|E(S, S^c)|}{|\mathrm{Cut}_I(S)|}, \qquad \mathrm{Cut}_I(S) := \{\{u, v\} \in I : |\{u, v\} \cap S| = 1\},$$
and define the cut-normalization ratio $\eta := \frac{\lambda_{\mathrm{cut}} |I|}{|E|}$. For a $d$-regular $n$-vertex graph $G$ with second adjacency eigenvalue $\lambda_2$ (for bipartite $d$-regular graphs, second largest singular value $\lambda_2$), Fiedler's Rayleigh quotient gives $\lambda_2(L) = d - \lambda_2$, Cheeger edge expansion $\phi(G) := \min_{1 \le |S| \le n/2} \frac{|E(S, S^c)|}{|S|} \ge \frac{d - \lambda_2}{2}$, and on all-pairs demands $I = \binom{V}{2}$:
$$\lambda_{\mathrm{cut}}\!\left(G, \binom{V}{2}\right) \ge \lambda_{\mathrm{spec}} := \frac{d - \lambda_2}{n}.$$

---

### Theorem 14B-1A (Causal Rectangle Forcing, Polymatroid Structure, Exact Subset Identity, & Random-Cut Bound)

*For every undirected network $(G, I)$ and every zero-error causal network coding protocol of rate $B$ (conditioned on any internal randomness):*

1. **(Causal Rectangle Forcing & Common-Forced Mutual Information):** For every vertex subset $S \subseteq V$,
   $$H\big(M_{\mathrm{Forced}(S)} \mid W_{E_{\mathrm{touch}}(S)}\big) = 0 \implies h(S) \ge |\mathrm{Forced}(S)| \cdot B,$$
   and in particular $h(V) = |I| \cdot B$. Moreover, for any two vertex subsets $S, T \subseteq V$,
   $$h(S) + h(T) - h(S \cup T) = I\big(W_{E_{\mathrm{touch}}(S)}; W_{E_{\mathrm{touch}}(T)}\big) \ge |\mathrm{Forced}(S) \cap \mathrm{Forced}(T)| \cdot B.$$
2. **(Vertex-Touching Polymatroid):** The set function $S \mapsto h(S)$ is normalized ($h(\emptyset) = 0$), monotone ($S \subseteq T \implies h(S) \le h(T)$), and **submodular** on $2^V$:
   $$\forall S, T \subseteq V, \qquad h(S \cup T) + h(S \cap T) \le h(S) + h(T).$$
3. **(Exact Subset Cut-Forcing Identity & Random-Cut Normalization):** For every $S \subseteq V$ with $\mathrm{Forced}(S) \ne \emptyset$,
   $$|E_{\mathrm{touch}}(S)| \ge \lambda_{\mathrm{cut}}(G, I) \cdot |\mathrm{Forced}(S)|, \qquad \text{and} \qquad \eta = \frac{\lambda_{\mathrm{cut}}(G, I) \cdot |I|}{|E|} \le 1.$$

#### Proof

**Part (1).** Fix $S \subseteq V$ and let $C_1, \dots, C_q$ be the connected components of $G \setminus S$. Form the vertex partition $\mathcal{P}_S := \{\{v\} : v \in S\} \cup \{C_1, \dots, C_q\}$ of $V$. Every edge with endpoints in two distinct blocks of $\mathcal{P}_S$ lies in $E_{\mathrm{touch}}(S)$. Hence, fixing any realization $W_{E_{\mathrm{touch}}(S)} = w$, induction on rounds $t = 1, \dots, T$ shows that every block $B \in \mathcal{P}_S$ determines its internal edge traffic and its outgoing boundary transcripts solely from its own originating messages $M_{\mathrm{out}(B)}$ and the fixed boundary transcript $w$. Consequently, the conditioning event $\{W_{E_{\mathrm{touch}}(S)}(M) = w\}$ factors as a Cartesian product $\prod_{B \in \mathcal{P}_S} \mathcal{M}_B(w)$. Since the source vectors $\{M_{\mathrm{out}(B)}\}_{B \in \mathcal{P}_S}$ are mutually independent a priori, they remain mutually independent conditioned on $W_{E_{\mathrm{touch}}(S)} = w$.

Now take any demand $i = \{u, v\} \in \mathrm{Forced}(S)$, and write $M_i = (M_{u \to v}, M_{v \to u})$. By definition of $\mathrm{Forced}(S)$, $u$ and $v$ lie in **distinct** blocks $B(u) \ne B(v)$ of $\mathcal{P}_S$ (if $u \in S$ then $B(u) = \{u\} \not\ni v$; if $v \in S$ then $B(v) = \{v\} \not\ni u$; if $u, v \notin S$ then $S$ separates them into distinct components $C_r \ne C_{r'}$). Because $v \in B(v)$ decodes $M_{u \to v}$ deterministically from $(W_{E_{\mathrm{touch}}(S)}, M_{\mathrm{out}(B(v))})$, we have $H(M_{u \to v} \mid W_{E_{\mathrm{touch}}(S)}, M_{\mathrm{out}(B(v))}) = 0$. Since $M_{u \to v}$ is part of $M_{\mathrm{out}(B(u))}$ and $B(u) \ne B(v)$, conditional independence gives
$$H(M_{u \to v} \mid W_{E_{\mathrm{touch}}(S)}) = H(M_{u \to v} \mid W_{E_{\mathrm{touch}}(S)}, M_{\mathrm{out}(B(v))}) = 0.$$
Symmetrically $H(M_{v \to u} \mid W_{E_{\mathrm{touch}}(S)}) = 0$, so $H(M_i \mid W_{E_{\mathrm{touch}}(S)}) = 0$ for every $i \in \mathrm{Forced}(S)$ simultaneously. Thus $h(S) = H(W_{E_{\mathrm{touch}}(S)}) \ge H(M_{\mathrm{Forced}(S)}) = |\mathrm{Forced}(S)| B$. At $S = V$, $\mathrm{Forced}(V) = I$ and $W_E$ is a deterministic function of $M_I$, forcing $h(V) = H(W_E) = |I| B$.

For any $S, T \subseteq V$, note $E_{\mathrm{touch}}(S \cup T) = E_{\mathrm{touch}}(S) \cup E_{\mathrm{touch}}(T)$, so $h(S) + h(T) - h(S \cup T) = I(W_{E_{\mathrm{touch}}(S)}; W_{E_{\mathrm{touch}}(T)})$. Since $M_{\mathrm{Forced}(S) \cap \mathrm{Forced}(T)}$ is a deterministic function of $W_{E_{\mathrm{touch}}(S)}$ and also of $W_{E_{\mathrm{touch}}(T)}$, data processing yields $I(W_{E_{\mathrm{touch}}(S)}; W_{E_{\mathrm{touch}}(T)}) \ge H(M_{\mathrm{Forced}(S) \cap \mathrm{Forced}(T)}) = |\mathrm{Forced}(S) \cap \mathrm{Forced}(T)| B$.

**Part (2).** For any $S, T \subseteq V$, $E_{\mathrm{touch}}(S \cup T) = E_{\mathrm{touch}}(S) \cup E_{\mathrm{touch}}(T)$ while $E_{\mathrm{touch}}(S \cap T) \subseteq E_{\mathrm{touch}}(S) \cap E_{\mathrm{touch}}(T)$ (an edge touching $S$ and $T$ at opposite endpoints may miss $S \cap T$). By monotonicity and submodularity of Shannon entropy on edge sets,
$$h(S \cup T) + h(S \cap T) \le H\big(W_{E_{\mathrm{touch}}(S) \cup E_{\mathrm{touch}}(T)}\big) + H\big(W_{E_{\mathrm{touch}}(S) \cap E_{\mathrm{touch}}(T)}\big) \le h(S) + h(T).$$

**Part (3).** Consider again the partition $\mathcal{P}_S = \{\{v\} : v \in S\} \cup \{C_1, \dots, C_q\}$. An edge $e = \{u, v\} \in E$ crosses between two distinct blocks $B(u) \ne B(v)$ if and only if $e \in E_{\mathrm{touch}}(S)$ (edges in $E \setminus E_{\mathrm{touch}}(S)$ lie wholly inside a single component $C_r$), so every edge in $E_{\mathrm{touch}}(S)$ is counted **exact twice** in $\sum_{B \in \mathcal{P}_S} |E(B, B^c)|$:
$$\sum_{B \in \mathcal{P}_S} |E(B, B^c)| = 2 |E_{\mathrm{touch}}(S)|.$$
Likewise, a demand $\{u, v\} \in I$ crosses between distinct blocks of $\mathcal{P}_S$ if and only if $\{u, v\} \in \mathrm{Forced}(S)$, so
$$\sum_{B \in \mathcal{P}_S} |\mathrm{Cut}_I(B)| = 2 |\mathrm{Forced}(S)|.$$
Applying $|E(B, B^c)| \ge \lambda_{\mathrm{cut}} |\mathrm{Cut}_I(B)|$ to every block $B \in \mathcal{P}_S$, summing, and dividing by $2$ yields $|E_{\mathrm{touch}}(S)| \ge \lambda_{\mathrm{cut}} |\mathrm{Forced}(S)|$. Finally, choosing a uniformly random subset $R \subseteq V$ cuts every edge with probability $1/2$ and every demand with probability $1/2$, so $\mathbb{E}[|E(R, R^c)|] = |E|/2$ and $\mathbb{E}[|\mathrm{Cut}_I(R)|] = |I|/2$; hence some cut has $|E(R, R^c)| / |\mathrm{Cut}_I(R)| \le |E| / |I|$, proving $\lambda_{\mathrm{cut}} \le |E|/|I|$ and $\eta \le 1$. $\blacksquare$

---

### Theorem 14B-1B (Universal Saturation Ceiling for Single-Cover `Cluster-VGRN` on High-Girth Expanders & `ProductLiLi`)

*Let $\mathcal{C} = \{C_1, \dots, C_r\}$ ($C_i \subseteq V$) be any cluster family whose touched edge sets cover $E$ (i.e., $k_e := |\{i : e \in E_{\mathrm{touch}}(C_i)\}| \ge 1$ for every $e \in E$) with average edge-touch multiplicity $\bar{k} := \frac{1}{|E|}\sum_{e \in E} k_e = \frac{1}{|E|}\sum_{i=1}^r |E_{\mathrm{touch}}(C_i)| > 1$.*

1. **(Single-Cover `Cluster-VGRN` Upper Bound):** Whenever $\sum_{i=1}^r |\mathrm{Forced}(C_i)| > |I|$, every causal zero-error network code of rate $B$ obeys
   $$B \;\le\; B_{\mathrm{CVGRN}}(\mathcal{C}) \;:=\; \frac{\sum_{e \in E} (k_e - 1)}{\sum_{i=1}^r |\mathrm{Forced}(C_i)| - |I|} = \frac{(\bar{k} - 1) |E|}{\sum_{i=1}^r |\mathrm{Forced}(C_i)| - |I|}.$$
2. **(Universal Overlap Saturation Wall):** For **every** edge-covering cluster family $\mathcal{C}$ with $\bar{k} > 1$,
   $$B_{\mathrm{CVGRN}}(\mathcal{C}) \;\ge\; \lambda_{\mathrm{cut}} \cdot \frac{\bar{k} - 1}{\bar{k} - \eta} \qquad \Big(\text{and on } d\text{-regular all-pairs: } \ge \lambda_{\mathrm{spec}} \cdot \frac{\bar{k} - 1}{\bar{k} - \eta_{\mathrm{spec}}},\; \eta_{\mathrm{spec}} := \frac{\lambda_{\mathrm{spec}} |I|}{|E|}\Big).$$
   Because $\eta \le 1$, the lower bound $\frac{\bar{k} - 1}{\bar{k} - \eta}$ is monotonically **increasing** in $\bar{k}$ toward $1$; in particular, **every** cover with $\bar{k} \ge 2$ — including every $r$-ball cover $\mathcal{C}_r = \{B_r(v) : v \in V\}$ of **any** radius $r \ge 0$ on **any** graph of **any** girth $g$ — is hard-floored at
   $$B_{\mathrm{CVGRN}}(\mathcal{C}) \;\ge\; \frac{1}{2 - \eta} \lambda_{\mathrm{cut}} \;\ge\; \frac{1}{2} \lambda_{\mathrm{cut}}.$$
3. **(Universal Expander Vertex-Partition Wall — Arbitrary Block Sizes & Shapes):** If $G$ is $d$-regular with Cheeger edge expansion $\phi(G) \ge \frac{d - \lambda_2}{2}$, then for **every** vertex partition $\mathcal{C} = \{C_1, \dots, C_r\}$ of $V$ (regardless of girth, acyclicity, induced trees, or whether a giant block of size $> n/2$ is present!),
   $$B_{\mathrm{CVGRN}}(\mathcal{C}) \;\ge\; \frac{\phi(G)}{2 d} \cdot \lambda_{\mathrm{cut}} \;\ge\; \frac{d - \lambda_2}{4 d} \cdot \lambda_{\mathrm{spec}}.$$
   In particular, on any constant-degree expander family (including Benson's 12-cage $\mathrm{GH}(2, 2)$, Ramanujan $\mathrm{LPS}(5, 7)$, and random $d$-regular bipartite expanders, under both all-to-all $\binom{V}{2}$ and `ProductLiLi` $K_{A, B}$ demands), single-cover `Cluster-VGRN` can **never** beat $\Omega(\lambda_{\mathrm{cut}})$, failing to capture any super-constant part of the $\Theta(\log n)$ Leighton–Rao flow-cut gap.

#### Proof

**Part (1).** Set $A_i := E_{\mathrm{touch}}(C_i)$ and $U_t := \bigcup_{i=1}^t A_i$ ($U_r = E$). Inducting $H(W_{U_{t-1}}) + H(W_{A_t}) \le H(W_{U_t}) + H(W_{U_{t-1} \cap A_t}) \le H(W_{U_t}) + \sum_{e \in U_{t-1} \cap A_t} H(W_e)$ over $t = 2, \dots, r$ counts each edge $e \in E$ exactly $k_e - 1$ times in the overlap sum, giving
$$\sum_{i=1}^r h(C_i) \le h(V) + \sum_{e \in E} (k_e - 1) H(W_e) \le |I| B + (\bar{k} - 1)|E|.$$
Applying Theorem 14B-1A(1) ($h(C_i) \ge |\mathrm{Forced}(C_i)| B$) to the left-hand side and solving for $B$ yields $B \le B_{\mathrm{CVGRN}}(\mathcal{C})$.

**Part (2).** Summing Theorem 14B-1A(3) ($|\mathrm{Forced}(C_i)| \le |E_{\mathrm{touch}}(C_i)| / \lambda_{\mathrm{cut}}$) over all $i = 1, \dots, r$ gives
$$\sum_{i=1}^r |\mathrm{Forced}(C_i)| \le \frac{1}{\lambda_{\mathrm{cut}}} \sum_{i=1}^r |E_{\mathrm{touch}}(C_i)| = \frac{\bar{k} |E|}{\lambda_{\mathrm{cut}}}.$$
If $\sum_{i=1}^r |\mathrm{Forced}(C_i)| \le |I|$, then $B_{\mathrm{CVGRN}}(\mathcal{C}) = +\infty$ and the claim is trivial; otherwise the denominator is positive and at most $\frac{\bar{k} |E|}{\lambda_{\mathrm{cut}}} - |I| = \frac{|E|}{\lambda_{\mathrm{cut}}}(\bar{k} - \eta)$, whence
$$B_{\mathrm{CVGRN}}(\mathcal{C}) \ge \frac{(\bar{k} - 1)|E|}{\frac{|E|}{\lambda_{\mathrm{cut}}}(\bar{k} - \eta)} = \lambda_{\mathrm{cut}} \cdot \frac{\bar{k} - 1}{\bar{k} - \eta}.$$
Replacing $\lambda_{\mathrm{cut}}$ by any lower bound $\lambda_{\mathrm{spec}} \le \lambda_{\mathrm{cut}}$ replaces $\frac{\lambda}{\bar{k} - \lambda |I|/|E|}$ by a smaller positive quantity (since $x \mapsto \frac{x}{\bar{k} - c x}$ is strictly increasing on $0 < x < \bar{k}/c$). For any $r$-ball cover $\mathcal{C}_r = \{B_r(v) : v \in V\}$, every edge $e = \{u, v\}$ belongs to $E_{\mathrm{touch}}(B_r(u))$ and $E_{\mathrm{touch}}(B_r(v))$, so $k_e \ge 2$ for every $e \in E$, giving $\bar{k} \ge 2$ and $\frac{\bar{k} - 1}{\bar{k} - \eta} \ge \frac{1}{2 - \eta} \ge \frac{1}{2}$.

**Part (3).** Let $\mathcal{C} = \{C_1, \dots, C_r\}$ be any vertex partition of $V$ into disjoint nonempty blocks. Each edge inside a block has $k_e = 1$, and each edge crossing between distinct blocks has $k_e = 2$, so $\sum_{e \in E} (k_e - 1) = |E_{\mathrm{cross}}(\mathcal{C})| = \frac{1}{2}\sum_{i=1}^r |E(C_i, C_i^c)|$ and $1 \le \bar{k} \le 2$.

- *Case 1 ($\max_i |C_i| \le n/2$):* By Cheeger expansion, $|E(C_i, C_i^c)| \ge \phi(G) |C_i|$ for every $i$, so
  $$(\bar{k} - 1)|E| = |E_{\mathrm{cross}}(\mathcal{C})| = \frac{1}{2} \sum_{i=1}^r |E(C_i, C_i^c)| \ge \frac{\phi(G)}{2} n = \frac{\phi(G)}{d} |E|,$$
  giving $\bar{k} - 1 \ge \phi(G)/d$. Since $\bar{k} \le 2$ and $\eta \ge 0$, Part (2) yields $B_{\mathrm{CVGRN}}(\mathcal{C}) \ge \lambda_{\mathrm{cut}} \frac{\bar{k} - 1}{2} \ge \frac{\phi(G)}{2 d} \lambda_{\mathrm{cut}}$.
- *Case 2 (some block, say $C_1$, has $|C_1| > n/2$):* Then every other block $C_i$ ($i \ge 2$) satisfies $|C_i| < n/2$, so $|E(C_i, C_i^c)| \ge \phi(G)|C_i|$. Using $|\mathrm{Forced}(C_1)| \le |I|$ and Theorem 14B-1A(3) on $i \ge 2$,
  $$\sum_{i=1}^r |\mathrm{Forced}(C_i)| - |I| \le \sum_{i=2}^r |\mathrm{Forced}(C_i)| \le \frac{1}{\lambda_{\mathrm{cut}}} \sum_{i=2}^r |E_{\mathrm{touch}}(C_i)| \le \frac{d}{\lambda_{\mathrm{cut}}} \sum_{i=2}^r |C_i| \le \frac{d}{\lambda_{\mathrm{cut}} \phi(G)} \sum_{i=2}^r |E(C_i, C_i^c)| \le \frac{2 d}{\lambda_{\mathrm{cut}} \phi(G)} |E_{\mathrm{cross}}(\mathcal{C})|,$$
  where the final inequality holds because every edge in $E(C_i, C_i^c)$ ($i \ge 2$) crosses between distinct blocks of $\mathcal{C}$ and is counted at most twice across $i \ge 2$. Dividing $|E_{\mathrm{cross}}(\mathcal{C})|$ by this upper bound gives $B_{\mathrm{CVGRN}}(\mathcal{C}) \ge \frac{\phi(G)}{2 d} \lambda_{\mathrm{cut}}$ unconditionally! $\blacksquare$

*Empirical Verification (`probe_alien14b.py` Probes 1A & 1B):* Across all 9 explicit cages and expanders — including Benson's 12-cage $\mathrm{GH}(2, 2)$ ($n = 126, m_e = 189, d = 3, g = 12, \mathrm{diam} = 6, \lambda_2 = \sqrt{6} \approx 2.449$) and bipartite Ramanujan $\mathrm{LPS}(5, 7)$ on $\mathrm{PGL}(2, \mathbb{F}_7)$ ($n = 336, m_e = 1{,}008, d = 6, g = 6, \lambda_2 = 4 < 2\sqrt{5}$) — zero violations occur across singletons (`0b`), star/tree partitions (`tree`), and all overlapping $r$-ball progressions $B_0 \dots B_4$ on $\mathrm{GH}(2, 2)$ ($2.276\times$–$3.255\times$ above sparsest cut!) and $B_0 \dots B_2$ on $\mathrm{LPS}(5, 7)$ ($1.700\times$–$1.990\times$ above sparsest cut!).

---

### Theorem 14B-1C (Full `146`-Orbit Heawood `9/32` Pure-Shannon Theorem & Ingleton / Kinser $I_5$ Polymatroid Wall)

*Let $G_{\mathrm{Hea}} = (A \sqcup B, E)$ be the $14$-vertex, $21$-edge, $3$-regular girth-$6$ Heawood graph (point-line incidence graph of $\mathrm{PG}(2, \mathbb{F}_2)$, $|\mathrm{Aut}(G_{\mathrm{Hea}})| = 336$, partitioning $2^{14}$ into exact `146` subset orbits) with the `28` distance-$3$ non-edge cross-part demands $I = \{(p, \ell) \in A \times B : (p, \ell) \notin E\}$ ($\lambda_{\mathrm{flow}} = 1/4 = 8/32$, $\lambda_{\mathrm{cut}} = 1/3$, bipartite $2$-orientation directional Shannon $= 3/8$).*

1. **(Exact Multi-Cluster Pure-Shannon Beat Over Sparsest Cut — $B \le 9/32 < 1/3$):** Every zero-error causal network coding protocol on $(G_{\mathrm{Hea}}, I)$ (even arbitrarily nonlinear and arbitrarily interactive!) satisfies
   $$B \;\le\; \frac{9}{32} = 0.28125 \;<\; \frac{1}{3} = \lambda_{\mathrm{cut}} \;<\; \frac{3}{8},$$
   closing `62.5%` of the gap from sparsest cut (`1/3`) to multicommodity flow (`1/4`). This bound is the **exact optimum** of the `146`-orbit vertex-touching Shannon polymatroid LP (`6,074` constraints) and is certified unconditionally by an explicit **14-row exact rational Farkas dual certificate** over $\mathbb{Q}$.
2. **(Ingleton & Kinser $I_5$ Saturation at `9/32`):** The unique-rate exact rational primal optimum on the `146`-orbit polymatroid attains
   $$B^* = \frac{9}{32}, \quad h(V) = \frac{63}{8}, \quad h(\mathrm{sing}) = \frac{33}{16}, \quad h(\mathrm{edge}) = \frac{25}{8}, \quad h(K_{1,2}) = \frac{67}{16},$$
   and suffers **`0 / 150,000` violations** of Ingleton's inequality (`min_slack = 0.000000`) and **`0 / 100,000` violations** of Kinser's 5-variable linear-rank inequality $I_5$ (`min_slack = 0.000000`). Hence neither Shannon entropy nor Ingleton / Kinser $I_5$ on the vertex-touching polymatroid $h(S)$ can close the final `1/32` gap down to $\lambda_{\mathrm{flow}} = 1/4$.

#### Proof

**Part (1) (Exact 14-Row Pure-Shannon Rational Farkas Certificate).** Averaging $h(S) = H(W_{E_{\mathrm{touch}}(S)})$ over $\mathrm{Aut}(G_{\mathrm{Hea}})$ preserves every Shannon inequality, forced-demand inequality, common-forced mutual-information inequality, and partition capacity inequality while collapsing $2^{14}$ variables to the `146` orbit variables $h_0, \dots, h_{145}$ (with $h_0 = 0$ and $h_{145} = h(V)$). Using the deterministic canonical orbit indexing of [probe_alien14b.py](probe_alien14b.py) (where $o_1 = \mathrm{sing}$ [`1v`], $o_6 = \{1,2,3,4\}$ [`4v`], $o_{11} = \mathrm{edge}$ [`2v`], $o_{15} = K_{1,2}$ [`3v`], $o_{21} = \{1,2,3,4,7\}$ [`5v`], $o_{27} = S_A = \{0,2,4,6,7\}$ [`5v`, `fd=28`], $o_{46} = \{1,2,3,4,7,8\}$ [`6v`], $o_{48} = \{0,1,4,5,7,8\}$ [`6v`, two disjoint $K_{1,2}$'s], $o_{86}$ [`7v`], $o_{109}$ [`8v`], $o_{125}$ [`8v`], $o_{126}$ [`9v`], $o_{131}$ [`10v`, `fd=28`], $o_{145} = V$ [`14v`]), consider the following **14 unconditionally valid pure-Shannon inequalities** (by Theorem 14B-1A(1)–(2) and Theorem 14B-1B(1)):

| # | Multiplier $\mu$ | Pure-Shannon Inequality | Geometric Source |
| -: | :---: | :--- | :--- |
| 1 | `1/16` | $h_{21} - h_{46} - h_{48} + h_{86} \le 0$ | 1-step submodularity ($5 \to 6,6 \to 7$) |
| 2 | `3/64` | $4 B - 2 h_{15} + h_{48} \le 0$ | Common-forced MI: two disjoint $K_{1,2}$'s share `4` forced demands |
| 3 | `1/32` | $h_{86} - h_{109} - h_{125} + h_{126} \le 0$ | 1-step submodularity ($7 \to 8,8 \to 9$) |
| 4 | `1/32` | $4 B - h_1 - h_6 + h_{27} \le 0$ | Common-forced MI: $o_6$ + disjoint singleton $\to S_A$ (`4` shared) |
| 5 | `1/32` | $h_6 - 2 h_{21} + h_{46} \le 0$ | 1-step submodularity ($4 \to 5,5 \to 6$) |
| 6 | `1/32` | $28 B - h_{27} \le 0$ | Causal Rectangle Forcing on $S_A$ ($|\mathrm{Forced}(S_A)| = 28$) |
| 7 | `1/32` | $h_{46} - 2 h_{86} + h_{125} \le 0$ | 1-step submodularity ($6 \to 7,7 \to 8$) |
| 8 | `5/224` | $-28 B + h_{145} \le 0$ | Deterministic total entropy $h(V) \le |I| B = 28 B$ |
| 9 | `1/48` | $h_{11} + 4 h_{15} - h_{145} \le 12$ | Vertex partition: $4 K_{1,2} \sqcup 1\text{ edge}$ ($4 \cdot 7 + 5 - 21 = 12$) |
| 10 | `1/64` | $28 B - h_{131} \le 0$ | Causal Rectangle Forcing on $o_{131}$ ($|\mathrm{Forced}(o_{131})| = 28$) |
| 11 | `1/64` | $h_{109} - 2 h_{126} + h_{131} \le 0$ | 1-step submodularity ($8 \to 9,9 \to 10$) |
| 12 | `1/64` | $h_{48} - 2 h_{86} + h_{109} \le 0$ | 1-step submodularity ($6 \to 7,7 \to 8$) |
| 13 | `1/96` | $h_1 - 2 h_{11} + h_{15} \le 0$ | 1-step submodularity ($\mathrm{sing} \to \mathrm{edge},\mathrm{edge} \to K_{1,2}$) |
| 14 | `1/672` | $14 h_1 - h_{145} \le 21$ | Vertex partition: $14$ singletons ($14 \cdot 3 - 21 = 21$) |

Summing each row weighted by its positive rational multiplier $\mu$ cancels **every** variable $h_1, \dots, h_{145}$ identically (checked term-by-term over exact `fractions.Fraction` in [probe_alien14b.py](probe_alien14b.py)):
- Coefficient of $B$: $\frac{3}{64}\cdot 4 + \frac{1}{32}\cdot 4 + \frac{1}{32}\cdot 28 + \frac{5}{224}\cdot(-28) + \frac{1}{64}\cdot 28 = \frac{3}{16} + \frac{1}{8} + \frac{7}{8} - \frac{5}{8} + \frac{7}{16} = \mathbf{1}$.
- Right-hand side: $\frac{1}{48}\cdot 12 + \frac{1}{672}\cdot 21 = \frac{1}{4} + \frac{1}{32} = \mathbf{\frac{9}{32}}$.

Thus $B \le \frac{9}{32}$ holds unconditionally.

**Part (2).** Solving the full `146`-orbit LP (including all 1-step submodularity, monotonicity, capacity, cut, partition, and cutting-plane common-forced mutual-information inequalities up to size $7$) in [probe_alien14b.py](probe_alien14b.py) (`Probe 1C`) produces the matching primal optimum $B^* = 9/32$, confirming zero duality gap. Evaluating `150,000` random/low-weight Ingleton combinations $h(A \cup B) + h(A \cup C) + h(A \cup D) + h(B \cup C) + h(B \cup D) - h(A) - h(B) - h(C \cup D) - h(A \cup B \cup C) - h(A \cup B \cup D)$ and `100,000` random Kinser $I_5$ combinations yields `0` violations (`min_slack = 0.000000`). $\blacksquare$

---

## Section 2 — Probe 2 (Crack 4A): Track 82's `43 > 42` Hole, Exact Asymmetric Phase Diagram, `2.161 N` Moore Wall Demolition, & Verified Drop-In `2N + 10⌊N/512⌋ - 2` Record

Recall from `Track67Flags.lean` that for a permutation $F \in S_{2^n}$, `Separated F j k` asserts that every Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ which is both $j$-cheap from input coordinates $X$ (`Cheap (aff (coords id)) j f`) and $k$-cheap from output coordinates $Y = F(X)$ (`Cheap (aff (coords F)) k f`) must be constant, and `Track67Flags.two_end` gives
$$\mathrm{Separated}(F, j, k) \implies T_{\mathrm{clean}}(F) \ge n + j + k.$$
Recall also from `Track72Counting.lean` that the number of $m$-output $k$-AND programs on $n$ inputs is bounded by $2^{\mathrm{bits}(n, m, k)}$ where
$$\mathrm{bits}(n, m, k) = k(2n + k + 1) + m(n + k + 1).$$

---

### Theorem 14B-2A (Exact Asymmetric Phase Diagram of `Separated(F, j, k)` & Universal Decision-Tree Indicator Circuit)

1. **(Universal Decision-Tree Indicator Circuit Lemma):** For every $n \ge 2$ and every subset $S \subseteq \mathbb{F}_2^n$ of size $m = |S| \ge 2$, the indicator function $\mathbf{1}_S : \mathbb{F}_2^n \to \mathbb{F}_2$ satisfies
   $$\mathrm{MC}(\mathbf{1}_S) \;\le\; n + m - 4.$$
2. **(Universal Split-Table `MC` Upper Bound):** For every $n \ge 2$ and every Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$, setting $n_1 = \lfloor n/2 \rfloor$ and $n_2 = \lceil n/2 \rceil$,
   $$\mathrm{MC}(f) \;\le\; 2 \cdot 2^{n_1} + 2^{n_2} - n - 2 \;\le\; 3 \cdot 2^{n/2} - n - 2.$$
3. **(Complete Asymmetric Phase Diagram of `Separated(F, j, k)` for All $0 \le k \le n - 2$, $r := n - 1 - k$):**
   - **Existential Lower Bound (Binomial Orbit + Reed–Muller Weight Floor):**
     - At $k = 0$: whenever $(n + 1) + \mathrm{bits}(n, 1, j) < \log_2 \binom{2^n}{2^{n-1}}$, there exists $F \in S_{2^n}$ satisfying `Separated(F, j, 0)`. This sharpens Track 82's involution bound $(n + 1) + \mathrm{bits}(n, 1, j) < 2^{n-1}$ (`Track82Asymmetric.unbalanced`) by a factor of $\sqrt{2}$ in $j$: it already **shatters the symmetric `3n - 6` ceiling at $n = 9$** ($j = 14 \implies T_{\mathrm{clean}} \ge \mathbf{23} > 21$), boosts $n = 16$ from Track 82's `43` (formula max $j = 164 \implies 180$) to **$j = 239 \implies T_{\mathrm{clean}} \ge \mathbf{255}$**, and reaches $j = (1 - o(1)) 2^{n/2}$ asymptotically — matching Part (2) up to a constant factor of `3`!
     - For general $0 \le k \le n - 2$: whenever $\mathrm{bits}(n, 1, k) + \mathrm{bits}(n, 1, j) < \log_2 \binom{2^n}{2^r}$, there exists $F \in S_{2^n}$ satisfying `Separated(F, j, k)`, giving exponential $j = \Omega(\sqrt{(k + 1) 2^{n - 1 - k}})$ throughout $k \le n - 2\log_2 n - O(1)$.
   - **Universal Upper Bound (All Permutations $F \in S_{2^n}$):** For **every** permutation $F \in S_{2^n}$ and every $0 \le k \le n - 2$,
     $$\mathrm{Separated}(F, j, k) \implies j \;<\; \min\!\Big(n + 2^{n - 1 - k} - 4,\;\; 2 \cdot 2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil} - n - 2\Big)$$
     (and at $k = n - 2$, $r = 1$: $j < n - 2$; at $k = n - 3$, $r = 2$: `Track82Plane.plane_witness` further sharpens $n$ to $n - 2$, recovering the exact symmetric `3n - 6` ceiling at $j = k = n - 3$).

#### Proof

**Part (1).** Because $|S| = m \ge 2$, we build a binary coordinate-splitting decision tree with $m$ leaves separating the points of $S$:
- At the root, choose a coordinate $j_0 \in \{0, \dots, n - 1\}$ taking both values $0$ and $1$ on $S$. Its two child indicators are $x_{j_0}$ and $1 \oplus x_{j_0}$ (**`0` `AND` gates**).
- Recursively, at every non-root internal node $v$ with subset $S_v \subseteq S$ ($|S_v| \ge 2$) and already-computed node indicator $I_v(x)$, choose a coordinate $j_v$ splitting $S_v$ into nonempty $S_{v, 0}, S_{v, 1}$. Compute $I_{v, 1}(x) := I_v(x) \cdot x_{j_v}$ (**`1` `AND` gate**) and $I_{v, 0}(x) := I_v(x) \oplus I_{v, 1}(x)$ (**`0` `AND` gates**).

A binary tree with $m$ leaves has $m - 1$ internal nodes (`1` root + `m - 2` non-root), consuming exactly **`m - 2` `AND` gates**. Its $m$ leaf indicators $I_1(x), \dots, I_m(x)$ form a partition of unity ($\sum_{t=1}^m I_t(x) = 1$, $I_t I_{t'} = 0$) identifying each point $s_t \in S$ ($I_t(s_{t'}) = \delta_{t, t'}$). Moreover, for every $x \in \mathbb{F}_2^n$, the unique active leaf $t(x)$ (with $I_{t(x)}(x) = 1$) already agrees with $x$ on coordinate $j_0$ by the root split. For each of the remaining $n - 1$ coordinates $i \ne j_0$, form the interpolated coordinate
$$h_i(x) := \bigoplus_{t=1}^m s_{t, i} \cdot I_t(x) \qquad (\mathbf{0}\text{ AND gates, pure XOR of leaf indicators}).$$
Then $x \in S \iff x = s_{t(x)} \iff \forall i \ne j_0,\; 1 \oplus x_i \oplus h_i(x) = 1$. Multiplying these $n - 1$ affine-in-$(\{x_i\}, \{I_t\})$ equality flags takes **`n - 2` `AND` gates**. Grand total: $(m - 2) + (n - 2) = n + m - 4$ `AND` gates (verified exact on `75/75` random subsets of sizes $2, 4, 8$ on $\mathbb{F}_2^6$ in [probe_alien14b.py](probe_alien14b.py) `Probe 2B`).

**Part (2).** Split $x = (x', x'') \in \mathbb{F}_2^{n_1} \times \mathbb{F}_2^{n_2}$. Compute all $2^{n_1} - n_1 - 1$ nonlinear monomials in $x'$ (each via $1$ `AND` from a smaller monomial) and all $2^{n_2} - n_2 - 1$ nonlinear monomials in $x''$. Every point indicator $\mathbf{1}_{x' = a}$ lies in the XOR span of $x'$-monomials and every slice $f_a(x'') := f(a, x'')$ lies in the XOR span of $x''$-monomials. Computing $f(x', x'') = \bigoplus_{a \in \mathbb{F}_2^{n_1}} \mathbf{1}_{x' = a} \cdot f_a(x'')$ uses at most $2^{n_1}$ additional `AND` gates, totaling $(2^{n_1} - n_1 - 1) + (2^{n_2} - n_2 - 1) + 2^{n_1} = 2 \cdot 2^{n_1} + 2^{n_2} - n - 2$.

**Part (3).**
- *Existential lower bound:* Every nonconstant $g \in \mathrm{Cheap}(\mathrm{aff}(\mathrm{coords}\,\mathrm{id}), k)$ has algebraic degree $\deg(g) \le k + 1$ (`Track67Degree.Program.degree`), hence lies in $\mathrm{RM}(k + 1, n) \setminus \{0, 1\}$. By the Reed–Muller minimum-distance theorem, its Hamming weight $w = |g^{-1}(1)|$ satisfies $2^r \le w \le 2^n - 2^r$ ($r = n - 1 - k$). When $F \sim S_{2^n}$ is uniformly random, $g \circ F$ is uniformly distributed over all $\binom{2^n}{w}$ Boolean functions of weight $w$, and $\binom{2^n}{w} \ge \binom{2^n}{2^r}$. At $k = 0$, $g \in \mathrm{aff}(X) \setminus \{0, 1\}$ has exact weight $2^{n-1}$ and there are $< 2^{n+1}$ such $g$; for general $k$, there are $\le 2^{\mathrm{bits}(n, 1, k)}$ such $g$. Meanwhile $|\mathrm{Cheap}_X(j)| \le 2^{\mathrm{bits}(n, 1, j)}$. A union bound over $(g, f)$ shows $\Pr_F[\neg \mathrm{Separated}(F, j, k)] < 1$ whenever the stated bit inequality holds.
- *Universal upper bound:* Pick any affine $r$-subspace $A \subseteq \mathbb{F}_2^n$ ($r = n - 1 - k \ge 1$, $|A| = 2^r$). Since $A$ is cut out by $k + 1$ affine hyperplanes, $\mathbf{1}_A(y)$ is a product of $k + 1$ affine forms, so $\mathbf{1}_A \circ F \in \mathrm{Cheap}_Y(k)$ (and is nonconstant since $1 \le 2^r \le 2^{n-1}$). Its preimage $S := F^{-1}(A)$ has size $m = 2^r \ge 2$, so by Parts (1) and (2), $\mathbf{1}_S = \mathbf{1}_A \circ F \in \mathrm{Cheap}_X(J)$ for $J := \min(n + 2^r - 4, 2 \cdot 2^{\lfloor n/2 \rfloor} + 2^{\lceil n/2 \rceil} - n - 2)$. Thus `Separated(F, J, k)` is false for **every** $F \in S_{2^n}$, forcing $j < J$. $\blacksquare$

*Structural Interpretation of the `43 > 42` Hole:* At $k = 0$, `Separated(F, j, 0)` simply asserts that every nonconstant output parity $\langle a, F(x) \rangle$ has scalar multiplicative complexity $> j$. Hence Track 82's `43 > 42` counterexample is **not** a bug in `two_end`; it reflects `two_end` degenerating into a pure 1-sided scalar `MC` lower bound, which easily reaches $\Theta(2^{n/2})$ non-uniformly while immediately hitting the 50-year-old explicit scalar `MC` lower-bound barrier (Razborov–Rudich) for explicit permutations!

---

### Theorem 14B-2B (Existential Demolition of the `2.161 N` Moore Wall by `Layout.Detects F 3 k`)

*Recall `Track82Moore.moore_log`: any linear detector injecting $\Lambda^k(\mathbb{F}_2^{2k})$ into $\mathrm{RM}(r, n)$ is hard-capped at $T_{\mathrm{clean}} \le (1 + \frac{1}{2}\log_2 5) n + O(\log n) \approx \mathbf{2.160964\, n}$ (at $\rho = 1/5$, $\kappa = 0.360964$). By contrast, `Track67Prescription.Layout.Detects F 3 k` itself (requiring every nonconstant $k$-cheap function $f \in \mathrm{Cheap}_Y(k)$ to have at least one nonzero degree-$3$ $X$-moment $\sum_x (\prod_{i \in s} x_i) f(x) \ne 0$, $|s| = 3$) faces **NO** `2.161 n` wall:*

*For every $n \ge 5$ and every $k \in \{0, \dots, n - 5\}$, a uniformly random permutation $F \sim S_{2^n}$ satisfies*
$$\Pr_{F \sim S_{2^n}}\!\big[\neg \mathrm{Layout.Detects}(F, 3, k)\big] \;\le\; 2^{\mathrm{bits}(n, 1, k)} \cdot \left(2^{-\binom{n}{3}} + (2^n + 1) \exp\!\big(-2^{n - 4 - k}\big)\right).$$
*In particular, taking $k = n - \lceil 2\log_2 n \rceil - O(1)$ proves the existence of $F \in S_{2^n}$ satisfying `Layout.Detects F 3 k` and hence (via `Track67Flags.moment_bound`) $T_{\mathrm{clean}}(F) \ge 2n + k - 5 = 3n - 2\log_2 n - O(1)$, shattering the `2.161 n` Moore ceiling already at **$n = 28$** ($k = 14 \implies T_{\mathrm{clean}} \ge \mathbf{65} = 2.3214\, n$, failure prob $< 2^{-411}$) and reaching **$2.8125\, n$** at $n = 128$ ($k = 109 \implies T_{\mathrm{clean}} \ge \mathbf{360}$)!*

#### Proof

Set $N := 2^n$ and $M_3 := \binom{n}{3}$, and let $V_3 \subseteq \mathbb{F}_2^N$ be the $M_3$-dimensional linear subspace spanned by the degree-$3$ monomials $\{\mathrm{Mono}(s) : s \in \binom{[n]}{3}\}$. Fix any nonconstant $g \in \mathrm{Cheap}(\mathrm{aff}(\mathrm{coords}\,\mathrm{id}), k)$ of Hamming weight $w := |g^{-1}(1)|$. By Reed–Muller minimum distance ($\deg(g) \le k + 1$), $2^{n - 1 - k} \le w \le N - 2^{n - 1 - k}$.

As $F \sim S_N$ is uniform, $h := g \circ F$ is uniformly distributed over all $\binom{N}{w}$ binary vectors of weight $w$, and $h$ vanishes on all degree-$3$ moments iff $h \in V_3^\perp$. By exact Fourier inversion on $\mathbb{F}_2^N$:
$$\Pr_{|h| = w}\big[h \in V_3^\perp\big] = 2^{-M_3} \sum_{u \in V_3} \mathbb{E}_{|h| = w}\!\big[(-1)^{\langle u, h \rangle}\big] = 2^{-M_3} + 2^{-M_3} \sum_{u \in V_3 \setminus \{0\}} \mathbb{E}_{|h| = w}\!\big[(-1)^{\langle u, h \rangle}\big].$$
Every nonzero $u \in V_3 \setminus \{0\}$ is a nonconstant function in $\mathrm{RM}(3, n)$ (and so is $\mathbf{1} \oplus u$), so by Reed–Muller minimum distance its Hamming weight $d := |u|$ satisfies $N/8 = 2^{n - 3} \le d \le 7 N / 8$. Replacing $h \mapsto \mathbf{1} \oplus h$ or $u \mapsto \mathbf{1} \oplus u$ preserves $|\mathbb{E}[(-1)^{\langle u, h \rangle}]|$, so assume without loss of generality that $2^{n - 1 - k} \le w \le N/2$ and $N/8 \le d \le N/2$.

Partition the $N$ coordinates into $d$ disjoint pairs $(a_1, b_1), \dots, (a_d, b_d)$ with $a_i \in \mathrm{supp}(u)$ and $b_i \notin \mathrm{supp}(u)$ (possible since $d \le N - d$), plus $N - 2d$ leftover coordinates outside $\mathrm{supp}(u)$. Let $k_i := |\mathrm{supp}(h) \cap \{a_i, b_i\}| \in \{0, 1, 2\}$. Conditioned on $(k_1, \dots, k_d)$ and the restriction of $h$ to the leftover coordinates, every split pair ($k_i = 1$) independently places its single $1$ at $a_i$ or $b_i$ with probability $1/2$ each; thus if **at least one** pair has $k_i = 1$, the conditional expectation of $(-1)^{\langle u, h \rangle}$ is identically $0$! Consequently,
$$\big|\mathbb{E}_{|h| = w}\big[(-1)^{\langle u, h \rangle}\big]\big| \;\le\; \Pr_{|h| = w}\big[\forall i \in [d],\; k_i \in \{0, 2\}\big] = \frac{[z^w]\,(1 + z^2)^d (1 + z)^{N - 2d}}{\binom{N}{w}}.$$
For any $r > 0$, $[z^w](1 + z^2)^d (1 + z)^{N - 2d} \le r^{-w} (1 + r^2)^d (1 + r)^{N - 2d}$. Choose $p := w / N \in (0, 1/2]$ and $r := \frac{p}{1 - p}$. By the 1-line binomial-mode inequality $(1 + r)^N / r^w = \big(p^p (1 - p)^{1 - p}\big)^{-N} \le (N + 1) \binom{N}{w}$, we obtain
$$\big|\mathbb{E}_{|h| = w}\big[(-1)^{\langle u, h \rangle}\big]\big| \;\le\; (N + 1) \left(\frac{1 + r^2}{(1 + r)^2}\right)^d = (N + 1) \big(1 - 2p(1 - p)\big)^d \le (N + 1) (1 - p)^d \le (N + 1) e^{-p d}.$$
Since $p d = (w/N) d \ge w / 8 \ge 2^{n - 1 - k} / 8 = 2^{n - 4 - k}$, substituting into the Fourier sum gives
$$\Pr_{|h| = w}\big[h \in V_3^\perp\big] \;\le\; 2^{-M_3} + \frac{2^{M_3} - 1}{2^{M_3}} (2^n + 1) \exp\!\big(-2^{n - 4 - k}\big) \;<\; 2^{-\binom{n}{3}} + (2^n + 1) \exp\!\big(-2^{n - 4 - k}\big).$$
Taking a union bound over all $\le 2^{\mathrm{bits}(n, 1, k)}$ functions $g \in \mathrm{Cheap}(k) \setminus \{0, 1\}$ completes the proof. Notice the `2.161 n` wall is strictly an artifact of **linearizing** $k$-cheapness into $\Lambda^d(U)$ ($\dim U \le 2k$), NOT an obstruction to `Layout.Detects F 3 k` itself! $\blacksquare$

---

### Theorem 14B-2C (Track 82 `Plan n r k` Coding Ladder, `2.0443 N` MRRW1 Ceiling, & Verified Drop-In `2N + 10⌊N/512⌋ - 2` Uniform World Record)

1. **(Exact Asymptotic Coding Optimization Ladder & `2.0443 N` Architecture Wall):** Inside Track 82's `Plan n r k` tag-header architecture (`Track82Family.allocate`), let $\rho = r/n$, $\kappa = k/n$, $\tau = L w / n$. The four architectural obligations (`hrows`, `hroom`, `htags`, `hd`) reduce asymptotically to maximizing $2 + (\kappa - \rho)$ over $0 < \rho < \kappa$ subject to
   $$\rho \ge H_2^{-1}(2\kappa), \qquad \tau = 1 - 3\kappa - 2\rho > 0, \qquad \delta = \frac{2\kappa}{\tau} < \frac{1}{2}, \qquad R_{\mathrm{need}} = \frac{2\kappa + H_2(\kappa)}{\tau} \le R_{\mathrm{code}}(\delta).$$
   Evaluating this program across the four fundamental binary code rate-distance curves yields the exact ladder:
   - **RS + GV Concatenated (Zyablov bound):** $\mathbf{2.019978\, N}$ (`10.23 / 512`, $\rho = 0.00582, \kappa = 0.02580, \tau = 0.9110, \delta = 0.0566$);
   - **Blokh–Zyablov Multi-Level Explicit Concatenated:** $\mathbf{2.026030\, N}$ (`13.33 / 512`, $\rho = 0.00817, \kappa = 0.03420, \tau = 0.8811, \delta = 0.0776$);
   - **Direct Binary Gilbert–Varshamov:** $\mathbf{2.036877\, N}$ (`18.88 / 512`, $\rho = 0.01292, \kappa = 0.04980, \tau = 0.8248, \delta = 0.1208$);
   - **MRRW1 First Linear-Programming Universal Binary Code Ceiling:** $\mathbf{2.044251\, N}$ (`22.66 / 512`, $\rho = 0.01655, \kappa = 0.06080, \tau = 0.7845, \delta = 0.1550$).
   In particular, **no binary tag code in all of coding theory** can push `Plan n r k` past `2.0443 N`!
2. **(Verified Drop-In Uniform World Record `2N + 10⌊N/512⌋ - 2` — `97.8%` of Zyablov Ceiling!):**
   For **every** $N \ge 262{,}144 = 2^{18}$, set $q := \lfloor N/512 \rfloor \ge 512$, $\ell := \lceil \log_2 N \rceil \ge 18$, $m := \ell + 10 \ge 28$, $r := 3q$, $k := 13q$, $w := \lfloor (11m + 4)/5 \rfloor$, $d := \lfloor w/8 \rfloor$, $b := \lfloor (\lfloor 2269 q / 20 \rfloor + m + 18) / m \rfloor + 1$, and $L := \lfloor (35 b + 18) / 19 \rfloor$. Then **all nine obligations** of `Track82Family.allocate` hold unconditionally, yielding an explicit polynomial-time uniform even permutation $F_N^{(3)} \in A_{2^N}$ obeying
   $$T_{\mathrm{clean}}(F_N^{(3)}) \;\ge\; 2N + 10\lfloor N/512 \rfloor - 2 = 2.01953125\, N - O(1) \qquad (\forall N \ge 262{,}144)$$
   — beating Track 82's `2N + 9⌊N/512⌋ - 2` (`528,894` at $N = 2^{18}$) by $+q$ Toffolis (**`529,406`** at $N = 2^{18}$, $+512$ Toffolis, `3.33×` Track 67's original `3q` excess!).

#### Proof of Part (2) (Complete Finite-$N$ `allocate()` Certification, Zero Stirling)

Let $N \ge 2^{18}$, so $q = \lfloor N/512 \rfloor \ge 512$, $512 q \le N < 512(q + 1)$, $\ell = \lceil \log_2 N \rceil \ge 18$, $m = \ell + 10 \ge 28$, and $q \ge 2^{\ell - 10} \ge 10\ell + 119$ (since at $\ell = 18, 19$: $q \ge 512 \ge 309$; for $\ell \ge 20$, $2^{\ell - 10}$ doubles while $10\ell + 119$ grows by $10$). We verify every obligation of `Track82Family.allocate`:

1. **Inner Greedy Code (`gv`):** $w = \lfloor (11m + 4)/5 \rfloor \implies 5w \ge 11m$, so `Track82Capacity.gv_eight` ($8^{88} < 7^{77} \cdot 2^{48}$) gives $2^m |\mathrm{ball}(w, \lfloor w/8 \rfloor)| < 2^w$ verbatim!
2. **8-Block Chunked Vandermonde Row Budget (`hrows`: $2^{26 q} \cdot 2^\ell \le \binom{N}{3q}$):** Write $q = 8 q_8 + s$ ($0 \le s \le 7$). Repeated Vandermonde convolution gives $\binom{N}{3q} \ge \binom{512 q}{3q} \ge \binom{4096}{24}^{q_8} \binom{512}{3}^s$. By exact integer arithmetic (`by decide` in Lean 4, asserted in [probe_alien14b.py](probe_alien14b.py) lines 1179–1180):
   $$\binom{4096}{24}^{10} \ge 2^{2088}, \qquad \binom{512}{3}^{10} \ge 2^{244}.$$
   Hence $\binom{N}{3q}^{10} \ge 2^{2088 q_8 + 244 s}$. Since $2088 q_8 + 244 s - 260 q = 8 q_8 - 16 s = q - 17 s \ge q - 119 \ge 10 \ell$, we get $2^{10(26 q + \ell)} \le \binom{N}{3q}^{10}$, hence $2^{26 q} \cdot \mathrm{width}(N) \le \binom{N}{3q}$.
3. **Ball Volume & Message Budget (`htags`: $2^{26 q} \cdot 2^\ell \cdot (|\mathrm{ball}(N, 13q + 1)| \cdot 3) \le 2^{m b}$):** Applying `ball_bound` at $a = 38$ to $N \le 512(q + 1)$ gives
   $$|\mathrm{ball}(N, 13q + 1)| \cdot 38^{512(q + 1)} \le 38^{13q + 1} \cdot 39^{512(q + 1)} = \big(38^{13} \cdot 39^{512}\big)^q \cdot \big(38 \cdot 39^{512}\big).$$
   By exact integer arithmetic (`by decide`, asserted in [probe_alien14b.py](probe_alien14b.py) lines 1181–1182):
   $$\big(38^{13} \cdot 39^{512}\big)^{20} \le 2^{1749} \cdot 38^{10240}, \qquad 38 \cdot 39^{512} \le 2^{25} \cdot 38^{512}.$$
   Therefore $|\mathrm{ball}(N, 13q + 1)|^{20} \le 2^{1749 q + 500} \implies |\mathrm{ball}(N, 13q + 1)| \le 2^{\lfloor 1749 q / 20 \rfloor + 26}$ (safe integer ceiling!). Multiplying by $2^{26 q} \cdot 2^\ell \cdot 3 \le 2^{26 q + (m - 10) + 2}$ yields total exponent
   $$26 q + \lfloor 1749 q / 20 \rfloor + 26 + (m - 10) + 2 = \lfloor 2269 q / 20 \rfloor + m + 18 < m b.$$
4. **RS Point Count (`hpt`: $L \le 2^m$):** Since $m = \ell + 10 \implies 2^m = 1024 \cdot 2^\ell \ge 1024 N > 512 \cdot 1024 q$, while $b \le \frac{2269 q}{20 \cdot 28} + 2 < 5 q$ and $L < 10 q \ll 2^m$.
5. **Concatenated Distance (`hd`: $2(13q + 1) < (L - b)(d + 1)$):** From $L = \lfloor (35b + 18)/19 \rfloor$ we have $19(L - b) \ge 16 b$; from $5w \ge 11m$ and $8(d + 1) \ge w + 1$ we have $40(d + 1) \ge 11m$. Multiplying gives $760(L - b)(d + 1) \ge 176 (m b)$. Since $20(m b) \ge 2269 q + 20 m + 361$,
   $$15200(L - b)(d + 1) \ge 176(2269 q + 20 m + 361) = 399{,}344 q + 3{,}520 m + 63{,}536 > 395{,}200 q + 30{,}400 = 15200 \cdot 2(13q + 1)$$
   (surplus $4{,}144 q + 3{,}520 m + 33{,}136 > 0$ for all $q, m \ge 0$!).
6. **Wire Room (`hroom`: $L w + (13q + 1) + 2(3q + 13q + 2) = L w + 45 q + 5 \le 512 q \le N$):** For every $m \ge 28$, $31 w \le 69 m$ holds (checked directly at $m = 28, 29, 30$: $1922 \le 1932$, $1984 \le 2001$, $2046 \le 2070$; for $m \ge 31$, $5w \le 11m + 4 \implies 155w \le 341m + 124 \le 345m = 5 \cdot 69 m$). Multiplying $19 L \le 35 b + 18$ by $31 w \le 69 m$ yields $589(L w) \le 2415(m b) + 1242 m$. Since $20(m b) \le 2269 q + 40 m + 360$,
   $$11{,}780 (L w) \le 5{,}479{,}635 q + 121{,}440 m + 869{,}400 \le 5{,}501{,}260 q - 58{,}900 = 11{,}780 (467 q - 5)$$
   whenever $21{,}625 q \ge 121{,}440 m + 928{,}300$, which holds for every $q \ge 6 m + 43$ — satisfied with massive margin for all $N \ge 2^{18}$ (at $q = 512, m \le 29$: $6 \cdot 29 + 43 = 217 \le 512$!). Applying `Track67Flags.moment_bound` yields $T_{\mathrm{clean}}(F_N^{(3)}) \ge 2N + 13q - 3q - 2 = 2N + 10\lfloor N/512 \rfloor - 2$. $\blacksquare$

---

## Section 3 — Probe 3 (Crack 4B): Universal Inverse-Degree Bound $\deg(F^{-1}) \le s + 1$, Sharp `2.000×` Ceiling for Degree+Rank & Track 61, & Track 51 Non-Tree Contrast

Let $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ be an arbitrary **bijection** computed by an arbitrary-depth `MC` circuit with $s \ge 1$ `AND` gates $g_1, \dots, g_s$ (so $\mathrm{MC}(F) \le s$):
$$g_i(x) = \ell_{i, 1}\big(x, g_1(x), \dots, g_{i-1}(x)\big) \cdot \ell_{i, 2}\big(x, g_1(x), \dots, g_{i-1}(x)\big), \qquad F(x) = L x + M g(x) + c_0,$$
where $L \in \mathbb{F}_2^{n \times n}$, $M \in \mathbb{F}_2^{n \times s}$, $c_0 \in \mathbb{F}_2^n$, and each $\ell_{i, 1}, \ell_{i, 2}$ is an affine form over $\mathbb{F}_2$.

---

### Theorem 14B-3A (Universal Inverse-Degree Theorem $\deg(F^{-1}) \le s + 1$ & Exact Sharpness)

1. **(Universal Inverse-Degree Ceiling):** For **every** bijection $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ with $\mathrm{MC}(F) \le s$ (arbitrary depth, arbitrary linear part $L$ — even singular $L$ — and arbitrary width $n \ge 1$), every output coordinate of the inverse map $F^{-1}$ has algebraic degree at most $s + 1$:
   $$\deg(F^{-1}) \;\le\; s + 1.$$
2. **(Exact Sharpness for Every $s \ge 1$):** On $n = 2s + 1$ bits, the depth-$1$, $s$-AND bijection `FeistelChain_s` defined by $y_{2k+2} = x_{2k+2} \oplus x_{2k} x_{2k+1}$ ($0 \le k < s$) and $y_j = x_j$ for all other indices achieves **exact equality** $\deg(F^{-1}) = s + 1$ for every $s \ge 1$.

#### Proof

**Part (1) (Depth-$s$ Affine Decision-Tree Pushforward).** We construct a binary affine decision tree of depth at most $s$ partitioning $\mathbb{F}_2^n$ into disjoint affine subspaces $\{A_\sigma\}$ of codimension $\le s$ on each of which $F|_{A_\sigma}$ is purely affine:
- Initialize the root cell as $A = \mathbb{F}_2^n$ (codimension $0$), where $g_1, \dots, g_0$ are already affine on $A$.
- Inductively at step $i = 1, \dots, s$, on any current affine cell $A$ of codimension $\le i - 1$ where $g_1|_A, \dots, g_{i-1}|_A$ are affine functions of $x$, the two inputs to gate $i$ restrict to affine forms $a_i(x), b_i(x)$ on $A$.
  - If $a_i|_A \equiv 0$, then $g_i|_A \equiv 0$ is already affine (no split; codimension unchanged).
  - If $a_i|_A \equiv 1$, then $g_i|_A \equiv b_i|_A$ is already affine (no split; codimension unchanged).
  - Otherwise, split $A$ along the single hyperplane $a_i(x) \in \{0, 1\}$ into two disjoint affine subcells $A_0 := A \cap \{a_i = 0\}$ and $A_1 := A \cap \{a_i = 1\}$, each of codimension $\mathrm{codim}(A) + 1 \le i$. On $A_0$, $g_i \equiv 0$ is affine; on $A_1$, $g_i \equiv b_i$ is **also affine**!

After $s$ steps, $\mathbb{F}_2^n = \bigsqcup_{\sigma} A_\sigma$ is partitioned into at most $2^s$ nonempty disjoint affine subspaces $A_\sigma$, each with $\mathrm{codim}(A_\sigma) \le s$, such that $g|_{A_\sigma}$ and hence $F|_{A_\sigma}$ is **purely affine** on every leaf $A_\sigma$.

Because $F$ is a **bijection**, each affine restriction $F|_{A_\sigma} : A_\sigma \to \mathbb{F}_2^n$ is injective, so its image $B_\sigma := F(A_\sigma)$ is an affine subspace of $\mathbb{F}_2^n$ of the **exact same dimension** $\dim(B_\sigma) = \dim(A_\sigma) \ge n - s$, i.e., **$\mathrm{codim}(B_\sigma) \le s$**! Moreover, $\{B_\sigma\}$ is a disjoint partition of $\mathbb{F}_2^n$, and on each image cell $B_\sigma$, the inverse $F^{-1}|_{B_\sigma} = (F|_{A_\sigma})^{-1}$ agrees with an affine map $L_\sigma(y)$. Consequently,
$$F^{-1}(y) = \bigoplus_{\sigma} \mathbf{1}_{B_\sigma}(y) \cdot L_\sigma(y).$$
Each affine subspace $B_\sigma$ of codimension $c_\sigma \le s$ is the zero-locus of $c_\sigma$ affine forms, so its indicator $\mathbf{1}_{B_\sigma}(y)$ has algebraic degree $c_\sigma \le s$. Multiplying by the affine map $L_\sigma(y)$ ($\deg \le 1$) gives $\deg(\mathbf{1}_{B_\sigma} \cdot L_\sigma) \le s + 1$ for every leaf $\sigma$, hence $\deg(F^{-1}) \le s + 1$.

**Part (2).** For `FeistelChain_s`, back-substitution gives $x_{2k} = y_{2k} \oplus y_{2k - 1} x_{2k - 2}$ for $k = 1, \dots, s$ with $x_0 = y_0$. Expanding yields
$$x_{2s} = y_{2s} \oplus y_{2s-1} y_{2s-2} \oplus y_{2s-1} y_{2s-3} y_{2s-4} \oplus \cdots \oplus y_{2s-1} y_{2s-3} \cdots y_3 y_1 y_0,$$
whose unique top monomial $y_0 y_1 y_3 \cdots y_{2s-1}$ has exact degree $s + 1$ (verified for $s = 1, 2, 3, 4$ in [probe_alien14b.py](probe_alien14b.py) `Probe 3A`). $\blacksquare$

---

### Theorem 14B-3B (Universal `< 2.000×` Hard Ceiling for Both Boyar–Find Degree+Rank and Track 61 Multi-Output `T61.B1` on ALL Bijections)

*Let $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ be **any** bijection with $\mathrm{MC}(F) = s \ge 1$. Then:*

1. **(Nonlinear Output Rank Cap $r_d(F^{-1}) \le s$):** At least $n - s$ linearly independent linear combinations of the coordinates of $F^{-1}(y)$ are purely affine in $y$. Consequently, for every degree $d \ge 2$, the nonlinear rank $r_d(F^{-1}) := \dim_{\mathbb{F}_2}\big(\mathrm{span}(\text{coords of } F^{-1}) \bmod \mathrm{RM}(d - 1, n)\big)$ obeys $r_d(F^{-1}) \le r_2(F^{-1}) \le s$.
2. **(Universal Boyar–Find Ceiling $< 2s$):** For every $d \in \{2, \dots, \deg(F^{-1})\}$,
   $$\mathrm{BF}_d(F^{-1}) := r_d(F^{-1}) + d - 2 \;\le\; s + (s + 1) - 2 \;=\; \mathbf{2s - 1 \;<\; 2s}.$$
3. **(Universal Kernel-Injection Cap $m_0 \le 2s$ & Linear-Dependence Bias Lemma):** There exists a subspace $K_Y \le \mathbb{F}_2^n$ of codimension $m_0 := \mathrm{codim}(K_Y) \le 2s$ (holding unconditionally for **all** $L$, even singular $L$!) such that $D_v F^{-1}(y) = F^{-1}(y + v) \oplus F^{-1}(y)$ is **constant** for every $v \in K_Y$. Consequently, for every $d \ge 2$ and every $f \in \mathrm{span}(\text{coords of } F^{-1}) \cap \mathrm{RM}(d, n)$, the $d$-th order alternating derivative $\Phi_d(f)$ factors through $W_0 := \mathbb{F}_2^n / K_Y$ ($\dim W_0 = m_0 \le 2s$) and obeys
   $$\mathrm{bias}_d(f) := \mathbb{E}_{v_1, \dots, v_d}\!\big[(-1)^{\Phi_d(f)(v_1, \dots, v_d)}\big] \;\ge\; 1 - \prod_{j=0}^{d-2} \big(1 - 2^{j - m_0}\big) \;\ge\; 2^{-(m_0 - d + 2)},$$
   capping Track 61's gap parameter at $A_0 \le m_0 - d + 2 \le 2s - d + 2$.
4. **(Universal Track 61 `T61.B1` Ceiling):** For **every** bijection $F$ with $\mathrm{MC}(F) = s \ge 1$, **every** $d \in \{2, \dots, s + 1\}$, and **every** output subspace $O \le \mathrm{span}(\text{coords of } F^{-1}) \cap \mathrm{RM}(d, n)$ of dimension $r$ with $\mathrm{Gap}(d, A_0, O)$ (`Track61TwoEnd.unrestricted_multiOutput_linear_middle`):
   $$\mathrm{T61.B1}(r, d, A_0) := r + d - 3 + \left\lceil \frac{A_0}{d} \right\rceil \;\le\; \mathbf{2s - 1 \;<\; 2s}$$
   *(and even under a conservative essential-variable budget $m_0 \le 3s - 1$ giving $A_0 \le 3s - d + 1$, $\mathrm{T61.B1} \le \mathbf{2s}$, never exceeding `2.0000×`!)*.

#### Proof

**Part (1).** Write $F(x) = L x + M g(x) + c_0$ with $M \in \mathbb{F}_2^{n \times s}$, and set $K_M := \{u \in \mathbb{F}_2^n : u^\top M = 0\}$. Since $\mathrm{rank}(M) \le s$, $\dim K_M \ge n - s$. For every $u \in K_M$, $\langle u, F(x) \rangle = \langle L^\top u, x \rangle + \langle u, c_0 \rangle$. If $u \in K_M \setminus \{0\}$ had $L^\top u = 0$, then $\langle u, F(x) \rangle$ would be constant on $\mathbb{F}_2^n$, contradicting surjectivity of the bijection $F$. Hence $L^\top|_{K_M}$ is injective, so $W := L^\top(K_M)$ has $\dim W = \dim K_M \ge n - s$. For every $w = L^\top u \in W$,
$$\langle w, F^{-1}(y) \rangle = \langle L^\top u, x \rangle = \langle u, y \rangle + \langle u, c_0 \rangle \in \mathrm{aff}(y).$$
Thus $\mathrm{span}(\text{coords of } F^{-1}) / \mathrm{aff}(y)$ has dimension at most $n - \dim W \le s$, proving $r_d(F^{-1}) \le r_2(F^{-1}) \le s$.

**Part (2).** Immediate from Part (1) ($r_d \le s$) and Theorem 14B-3A(1) ($d \le s + 1$): $r_d + d - 2 \le s + (s + 1) - 2 = 2s - 1$.

**Part (3).** Write the two affine inputs of gate $i$ as $\langle u_i, x \rangle + \text{aff}(g_{< i})$ and $\langle v_i, x \rangle + \text{aff}(g_{< i})$, and define $U_{\mathrm{gate}} := \mathrm{span}(u_1, v_1, \dots, u_s, v_s) \le (\mathbb{F}_2^n)^*$ ($\dim U_{\mathrm{gate}} \le 2s$) and $K_{\mathrm{gate}} := U_{\mathrm{gate}}^\perp \le \mathbb{F}_2^n$ ($\mathrm{codim}(K_{\mathrm{gate}}) \le 2s$). For every $h \in K_{\mathrm{gate}}$, induction on $i = 1, \dots, s$ gives $g_i(x + h) = g_i(x)$ identically for all $x \in \mathbb{F}_2^n$, whence
$$F(x + h) = L(x + h) + M g(x + h) + c_0 = F(x) + L h.$$
Notice $L|_{K_{\mathrm{gate}}}$ is **injective** even if $L$ is singular on $\mathbb{F}_2^n$: if $h \in K_{\mathrm{gate}}$ had $L h = 0$, then $F(h) = F(0)$, forcing $h = 0$ by bijectivity of $F$! Hence $K_Y := L(K_{\mathrm{gate}}) \le \mathbb{F}_2^n$ satisfies $\dim K_Y = \dim K_{\mathrm{gate}} \ge n - 2s$, i.e. $m_0 := \mathrm{codim}(K_Y) \le 2s$. For every $v = L h \in K_Y$ and every $y = F(x)$,
$$F^{-1}(y + v) = F^{-1}(F(x) + L h) = F^{-1}(F(x + h)) = x + h = F^{-1}(y) + h,$$
so $D_v F^{-1}(y) \equiv h$ is constant! Therefore, for every $d \ge 2$ and every $f \in \mathrm{span}(\text{coords of } F^{-1}) \cap \mathrm{RM}(d, n)$, $\Phi_d(f)(v_1, \dots, v_d) = D_{v_1} \cdots D_{v_d} f$ vanishes whenever any $v_i \in K_Y$, factoring through $W_0 = \mathbb{F}_2^n / K_Y$ ($\dim W_0 = m_0 \le 2s$).

Because $\Phi_d(f)$ is alternating over $\mathbb{F}_2$, $\Phi_d(f)(\bar{v}_1, \dots, \bar{v}_{d-1}, \bar{v}_d) \equiv 0$ whenever $\bar{v}_1, \dots, \bar{v}_{d-1} \in W_0$ are linearly dependent. Averaging over $\bar{v}_d \in W_0$ gives
$$\mathrm{bias}_d(f) = \Pr_{\bar{v}_1, \dots, \bar{v}_{d-1} \in W_0}\!\big[\Phi_d(f)(\bar{v}_1, \dots, \bar{v}_{d-1}, \cdot) \equiv 0\big] \ge \Pr\big[\bar{v}_1, \dots, \bar{v}_{d-1} \text{ dependent}\big] = 1 - \prod_{j=0}^{d-2}\big(1 - 2^{j - m_0}\big).$$
If $m_0 \le d - 2$, the probability is $1 \ge 2^{-(m_0 - d + 2)}$; if $m_0 \ge d - 1$, every factor in the product lies in $(0, 1]$ and the final factor ($j = d - 2$) is $1 - 2^{(d - 2) - m_0}$, yielding $1 - \prod \ge 2^{-(m_0 - d + 2)}$. Hence $2^{-A_0} \ge \mathrm{bias}_d(f) \ge 2^{-(m_0 - d + 2)}$, forcing $A_0 \le m_0 - d + 2$.

**Part (4).** Note first that any $f \in O$ with $\mathrm{Gap}(d, A_0, O)$ and $A_0 \ge 1$ cannot be affine (otherwise $\Phi_d(f) \equiv 0 \implies \mathrm{bias}_d(f) = 1 > 2^{-A_0}$), so $O \cap \mathrm{aff}(y) = \{0\}$ and Part (1) yields $r = \dim O \le s$! Also $d \le s + 1$ by Theorem 14B-3A(1) (for $d > s + 1$, every $f \in O$ has $\Phi_d(f) \equiv 0$).
- *Under $m_0 \le 2s$ ($A_0 \le 2s - d + 2$):*
  - At $d = 2$: $r + d - 3 + \lceil A_0 / 2 \rceil \le s - 1 + \lceil 2s / 2 \rceil = 2s - 1$.
  - For $3 \le d \le s + 1$ (so $s \ge 2$):
    $$s + d - 3 + \left\lceil \frac{2s - d + 2}{d} \right\rceil \le 2s - 1 \iff \left\lceil \frac{2s + 2}{d} \right\rceil \le s - d + 3 \iff 2s + 2 \le d(s - d + 3).$$
    The concave quadratic $q(d) = d(s - d + 3)$ satisfies $q(3) = 3s \ge 2s + 2$ ($\forall s \ge 2$) and $q(s + 1) = 2(s + 1) = 2s + 2$, hence $q(d) \ge 2s + 2$ on all of $[3, s + 1]$! Thus $\mathrm{T61.B1} \le 2s - 1$ for **every** $s \ge 1$ and **every** $d \in [2, s + 1]$.
- *Under relaxed $m_0 \le 3s - 1$ ($A_0 \le 3s - d + 1$ for $d \ge 3$, $A_0 \le 2s$ for $d = 2$):*
  For $3 \le d \le s + 1$, $s + d - 3 + \lceil (3s - d + 1)/d \rceil \le 2s \iff 3s + 1 \le d(s - d + 4)$, which holds on $[3, s + 1]$ since $d(s - d + 4)$ equals $3s + 3 > 3s + 1$ at both endpoints $d = 3$ and $d = s + 1$! (Both bounds independently verified across all $s \in [1..500], d \in [2..s+1]$ in [probe_alien14b.py](probe_alien14b.py) `Probe 3B`.) $\blacksquare$

---

### Theorem 14B-3C (Tree-Partition Blade Obstruction, Empirical Bijection Audit, & Synthetic Non-Tree $Q_4$-Matching Track 51 Breakout)

1. **(Hyperplane-Tree Blade Obstruction at $D = s + 1$):** Suppose $H : \mathbb{F}_2^n \to \mathbb{F}_2$ is piecewise-affine on a **binary hyperplane-tree** partition $\{B_\sigma\}$ of depth $s$ in $Y$-space (splitting first along a root affine hyperplane $\ell(y) \in \{0, 1\}$, then recursively to depth $s - 1$ in each half). Then $\deg(\ell \cdot H) \le s + 1$. Consequently, whenever $H$ attains maximum degree $D = s + 1$, $\ell(y)$ is a degree-$1$ blade annihilator of $\mathrm{top}_{s+1}(H)$, forcing Track 51's exterior index $s_{\mathrm{ext}}(H) = 0$ and $D + s_{\mathrm{ext}}(H) \le s + 1$.
2. **(Empirical Audit of `3,647` Canonical + `84` Shift-Invariant + Structured $s$-AND Bijections):** Across all `3,647` genuine canonical $s$-AND bijections found in `120,000` trials ($s \in \{2, 3, 4\}$, $n \in \{4..7\}$), all `84` exhaustive $1$-AND/bit shift-invariant bijections ($w = 4, n \in \{5, 6, 7\}$), Keccak $\chi_3, \chi_5, \chi_7$, and $F_{\mathrm{bij}}(m, t)$ (`(4,2), (5,2), (6,2), (6,3)`):
   - **Zero** violations of $\deg(F^{-1}) \le s + 1$;
   - **Zero** violations of $D + s_{\mathrm{ext}} \le s + 1$ (on `F_bij(4, 2)`: `0 / 15` nonzero output combinations have $s_{\mathrm{ext}} \ge 1$; on `Keccak chi_7`: `57 / 127` combinations have $s_{\mathrm{ext}} = 1$, but at $D = 4$ so $D + s_{\mathrm{ext}} = 5 \le 8$);
   - Maximum observed Boyar–Find ratio across all families is **`1.333×`** (`F_bij(6, 2)`: `BF = 8, s = 6`; canonical `s = 3, n = 5`: `BF = 4, s = 3`).
3. **(Synthetic Non-Tree $Q_4$-Matching Track 51 Breakout to `MC >= s + 2`):** Partition $\mathbb{F}_2^8 = Q_4 \times \mathbb{F}_2^4$ into $2^3 = 8$ disjoint codimension-$3$ affine subspaces $\{E_i \times \mathbb{F}_2^4\}_{i=0}^7$ via the explicit `8`-edge perfect matching of $Q_4$:
   $$\mathcal{M}_{Q_4} = \big\{(0000, 0001),\; (0010, 0110),\; (0011, 1011),\; (0100, 1100),\; (0101, 0111),\; (1000, 1010),\; (1001, 1101),\; (1110, 1111)\big\}.$$
   This matching has **zero closed hyperplanes** (no nonzero linear functional on $\mathbb{F}_2^4$ is constant on every edge of $\mathcal{M}_{Q_4}$), hence is genuinely **non-tree**. Assigning random affine functions $L_i(y)$ on each cell $E_i \times \mathbb{F}_2^4$, **`14 / 30` trials pass BOTH Track 51 $s = 1$ conditions simultaneously** (`D = 4`, zero blade-1 annihilators, and $\dim K_{\mathrm{ess}} = 0 < 8 - 4 - 2 = 2$), unconditionally certifying via `Track51.track51_master_capstone` that
   $$\mathrm{MC}(H) \;\ge\; D + s_{\mathrm{ext}} \;=\; 4 + 1 \;=\; \mathbf{5 \;=\; s + 2} > s + 1!$$

#### Proof

**Part (1).** Write $H = H_0 + H_1$, where $H_0$ is supported on $\{\ell(y) = 0\}$ and $H_1$ is supported on $\{\ell(y) = 1\}$. Every cell $B_\sigma \subseteq \{\ell = 1\}$ has codimension $\le s - 1$ inside the hyperplane $\{\ell = 1\}$, so its indicator in $\mathbb{F}_2^n$ is $\mathbf{1}_{B_\sigma}(y) = \ell(y) \cdot \mathbf{1}_{\widetilde{B}_\sigma}(y)$ with $\deg(\mathbf{1}_{\widetilde{B}_\sigma}) \le s - 1$. Multiplying $H$ by $\ell(y)$ annihilates $H_0$ ($\ell \cdot (1 \oplus \ell) = 0$) and leaves every term of $H_1$ invariant by Boolean idempotence ($\ell^2 = \ell$), so $\ell(y) H(y) = H_1(y)$ has degree at most $s + 1$. When $D = \deg(H) = s + 1$, $\ell \cdot H \in \mathrm{RM}(D, n)$ means $\ell \wedge \mathrm{top}_D(H) = 0$, killing Track 51's $s_{\mathrm{ext}} \ge 1$ blade condition.

**Parts (2)–(3).** Verified exhaustively and deterministically in [probe_alien14b.py](probe_alien14b.py) `Probes 3A & 3C`: every edge $(u, v) \in \mathcal{M}_{Q_4}$ has Hamming weight $\mathrm{hw}(u \oplus v) = 1$, the `16` endpoints partition $Q_4$, all `15` nonzero masks $m \in \{1..15\}$ cut at least one edge (`closed_hyps = 0`), and `14 / 30` random piecewise-affine functions pass both `blade_s_ext >= 1` and exact essential-kernel dimension $\dim K_{\mathrm{ess}} = 0$ (`8 > 0 + 4 + 2`), satisfying the full Track 51 $s = 1$ hypothesis (`Track51.mcCircuit_all_s_exterior_dichotomy`) to force $\mathrm{MC}(H) \ge 5 = s + 2$. $\blacksquare$
