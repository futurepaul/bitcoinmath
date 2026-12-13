# Single-Key Gowers $U^d$ Uniformity and Fixed-Degree Polynomial-Threshold Lower Bounds for Elliptic-Curve Parity via Multi-Shift Lang Character Sheaves

**Status:** Full self-contained mathematical proof draft (Phase 2 — incorporating all adversarial referee refinements from `gpt-6.3-astra`).  
**Track:** Track 1, Phase 2 (Bounty `#2C` extension — Single-Key Gowers $U^d$, $d$-Party NOF, `MAJ ∘ RealPTF_{d-1}`, and `SYM ∘ AND_{d-1}`).  
**Verification Script (single-threaded, exact directed-rounding `fractions.Fraction` enclosures, non-vacuous $p = 65537$ check, `0.56s`, zero violations):**
- [exp8_single_key_u3_lang_sheaf.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/phase2_gowers_ud_and_ptfd/exp8_single_key_u3_lang_sheaf.py)  
**Phase 1 Reference:** [PROOF_DRAFT.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md)

---

## Abstract & Main Results

Let $p \ge 5$ be prime and let $E : y^2 = f(x) := x^3 + ax + b$ over $\mathbb{F}_p$ ($\Delta = 4a^3 + 27b^2 \neq 0$) be a smooth short Weierstrass elliptic curve of **odd prime order** $n = \#E(\mathbb{F}_p)$. Fix **any single generator** $G \in E(\mathbb{F}_p) \setminus \{O\}$ (zero generator averaging), let $V := \{x \in \mathbb{F}_p : \exists\, y \in \mathbb{F}_p,\, y^2 = f(x)\}$ be the valid affine abscissae, and let $g_{\min}(x) := (-1)^{\min(k_{\mathrm{ev}}(x),\, n - k_{\mathrm{ev}}(x))}$ (**minimum-representative parity**) and $g_{\mathrm{ev}}(x) := (-1)^{k_{\mathrm{ev}}(x)}$ (**BIP-340 even-$y$ parity**) be the two canonical discrete-log parity functions on $V$, extended by $0$ outside $V$.

We generalize the Phase 1 genus-$4$ Lang-sheaf argument to arbitrary $m$-shift $(\mathbb{Z}/2\mathbb{Z})^m$-covers $H_S : y_i^2 = f(x + s_i)$ ($i = 1, \dots, m$) for any $m \ge 2$ pairwise distinct shifts $S = \{s_1, \dots, s_m\} \subset \mathbb{F}_p$. Although $H_S$ has genus $g(H_S) = 1 + 3(m - 1) 2^{m - 2}$ and $r := 2^{m - 1}$ points at infinity, each valid $m$-tuple of abscissae lifts to $2^m$ affine points on $H_S^\circ$, cancelling $r = 2^{m - 1}$ completely and leaving explicit linear-in-$m$ prefactors $\frac{3m}{2}$ ($g_{\min}$) and $\frac{3m + 1}{2}$ ($g_{\mathrm{ev}}$) uniform across **all** primes $p \ge 5$ and **all** odd-prime-order curves.

While complete-field Gowers $U^d$ cancellation for $p > d$ can also be deduced abstractly from the trace-function inverse theorem of **Fouvry–Kowalski–Michel** (2012/2014, Cor. 1.4 & Thm. 4.1; see Section 5), our direct multi-shift curve estimates supply the **explicit all-$p \ge 5$ uniform incomplete-interval bounds** required to control mixed-radix $d$-way box norms $\|M_V\|_{\square^d}$ on $\{0, 1\}^N$ ($N := \lfloor \log_2 p \rfloor$) and derive explicit fixed-generator Boolean circuit lower bounds for every arbitrary total Boolean extension on invalid inputs.

> ### Theorem 1 (Explicit Multi-Shift Character Sums on $H_S$ — All $p \ge 5$, All $m \ge 2$)
> Let $p \ge 5$ be prime, $E/\mathbb{F}_p$ smooth of odd prime order $n$, $G \in E(\mathbb{F}_p) \setminus \{O\}$, and $S = \{s_1, \dots, s_m\} \subset \mathbb{F}_p$ any $m \ge 2$ pairwise distinct shifts. Put $r := 2^{m - 1}$ and let $H_S$ be the smooth projective normalization of $H_S^\circ : \{y_i^2 = f(x + s_i)\}_{i=1}^m$. Then $H_S$ is geometrically irreducible of genus $g(H_S) = 1 + 3(m - 1) 2^{m - 2}$ with $r$ smooth $\mathbb{F}_p$-rational points at infinity. For $\boldsymbol{\alpha} = (\alpha_1, \dots, \alpha_m) \in (\mathbb{Z}/n\mathbb{Z})^m$, $\xi \in \mathbb{F}_p$, and $\boldsymbol{\eta} = (\eta_1, \dots, \eta_m) \in \mathbb{F}_p^m$ not all zero, the affine mixed character sum
> $$B_{\boldsymbol{\alpha}}(S; \xi, \boldsymbol{\eta}) \;:=\; \sum_{(x, y_1, \dots, y_m) \in H_S^\circ(\mathbb{F}_p)} e_p\!\Bigl(\xi x + \sum_{i=1}^m \eta_i y_i\Bigr)\, e_n\!\Bigl(\sum_{i=1}^m \alpha_i k(x + s_i, y_i)\Bigr)$$
> satisfies:
> $$\bigl|B_{\boldsymbol{\alpha}}(S; \xi, \boldsymbol{\eta})\bigr| \;\le\; \begin{cases} 3(m - 1) r\sqrt{p} + r & \text{if } (\xi, \boldsymbol{\eta}) = (0, \mathbf{0}) \text{ and } \boldsymbol{\alpha} \neq \mathbf{0}, \\ 3m r\sqrt{p} & \text{if } \boldsymbol{\eta} = \mathbf{0} \text{ and } \xi \neq 0, \\ (3m + 1) r\sqrt{p} & \text{if } \boldsymbol{\eta} \neq \mathbf{0}. \end{cases}$$

> ### Theorem 2 (Explicit $m$-Shift Parity Correlations & Optimal-Exponent Single-Key Gowers $U^d$ Uniformity)
> Under the hypotheses of Theorem 1, let $L_c(m), L_d(n), P_{\mathrm{off}}(p), P_{|I|}(p)$ be the explicit Fourier constants of Phase 1 (`PROOF_DRAFT.md`, Theorem 1), and for $|I| = X_1 = 2^N / Z$ ($Z \ge 4$ a power of $2$ with $2Z < p$, $N = \lfloor \log_2 p \rfloor$) let $P_{\mathrm{off}}^*(p, Z) := 1 + \frac{2}{\pi}\ln(2p/Z)$.
> 1. **Explicit incomplete $m$-shift correlations ($I \subseteq \mathbb{F}_p$, $0 \le |I| \le p$):**
>    $$\left|\sum_{u \in I} \prod_{i=1}^m g_{\min}(u + s_i)\right| \;\le\; \frac{3m}{2}\sqrt{p}\, L_d(n)^m \!\left(P_{\mathrm{off}}(p) + \frac{m - 1}{m}\frac{|I|}{p}\right) + \frac{|I|}{p}\!\left(\frac{1}{2} L_d(n)^m + \left(\frac{2}{n}\right)^{m - 1}\right),$$
>    $$\left|\sum_{u \in I} \prod_{i=1}^m g_{\mathrm{ev}}(u + s_i)\right| \;\le\; \frac{3m + 1}{2}\sqrt{p}\, L_c(p)^m\, L_c(n)^m\, P_{|I|}(p),$$
>    where $P_{\mathrm{off}}(p)$ and $P_{|I|}(p) = P_{\mathrm{off}}(p) + |I|/p$ may be sharpened to $P_{\mathrm{off}}^*(p, Z)$ and $P_{\mathrm{off}}^*(p, Z) + |I|/p$ whenever $|I| = 2^N / Z$ with $4 \le Z \le 2^{N - 1}$.
> 2. **Optimal-exponent single-key Gowers $U^d$ norm on $\mathbb{F}_p$ (every fixed $d \ge 2$):**
>    $$\|g_{\min}\|_{U^d} \;=\; O_d\!\left(p^{-1/2^d} \log p\right), \qquad \|g_{\mathrm{ev}}\|_{U^d} \;=\; O_d\!\left(p^{-1/2^d} \log^2 p\right),$$
>    where the logarithmic exponent ($1$ resp. $2$) is independent of $d$, and the exponent $-1/2^d$ is unconditionally tight: $\|g\|_{U^d} \ge p^{-1/2^d} (|V|/p)^{1/2} = (\frac{1}{\sqrt{2}} - o(1)) p^{-1/2^d}$.

> ### Theorem 3 (Mixed-Radix $d$-Way Box Norm & Exponential Fixed-Degree Circuit Lower Bounds — Single Fixed Generator)
> Let $N := \lfloor \log_2 p \rfloor$ and let $d \ge 2$ be fixed. Partition $\{0, 1\}^N \cong \prod_{j=1}^d [0, X_j)$ into $d$ contiguous mixed-radix chunks ($X_j = 2^{b_j}$, $\sum b_j = N$, $2^N < p$) via $\mathrm{split}_d(u_1, \dots, u_d) := u_1 + X_1 u_2 + \dots + (X_1\cdots X_{d-1}) u_d \in [0, 2^N) \subset \mathbb{F}_p$, and define the valid-only tensor $M_V(u_1, \dots, u_d) := g(\mathrm{split}_d(u_1, \dots, u_d))$ ($g \in \{g_{\min}, g_{\mathrm{ev}}\}$). Setting $X_2 = \dots = X_d = Y \asymp p^{\frac{1}{2d-1}}(\log p)^{-\frac{2\kappa_m}{2d-1}}$ ($m = 2^{d-1}$; $\kappa_m = m + 1$ for $g_{\min}$, $2m + 1$ for $g_{\mathrm{ev}}$) yields
> $$\|M_V\|_{\square^d} \;=\; O_d\!\left(p^{-\frac{1}{(2d - 1) 2^d}} (\log p)^{\frac{2\kappa_m}{(2d - 1) 2^d}}\right).$$
> Consequently, for **every** total Boolean extension $F : \{0, 1\}^N \to \{0, 1\}$ satisfying $(-1)^{F(x)} = g(x)$ on all valid abscissae $x \in V \cap [0, 2^N)$ (with arbitrary outputs on invalid inputs):
> 1. **Deterministic $d$-party NOF** (on the specified mixed-radix partition): linear communication complexity $c = \Omega_d(N)$ bits (exponentially many transcript leaves $2^c = 2^{\Omega_d(N)}$).
> 2. **$\mathrm{MAJ}_s \circ \mathrm{Poly}_{d-1}(\mathbb{F}_2)$** (arbitrary integer top threshold): $s = \Omega_d\!\bigl(\|M_V\|_{\square^d}^{-1}\bigr) = 2^{\Omega_d(N)}$.
> 3. **$\mathrm{MAJ}_s \circ \mathrm{IntPTF}_{d-1}^W$** (arbitrary integer top threshold): $s = \Omega_d\!\bigl((\log(4W+1))^{-1} \|M_V\|_{\square^d}^{-1}\bigr)$.
> 4. **$\mathrm{MAJ}_s \circ \mathrm{RealPTF}_{d-1}$** (arbitrary real bottom weights & arbitrary integer top threshold): $s = \Omega_d\!\bigl(N^{-(d-1)}(\log N)^{-1} \|M_V\|_{\square^d}^{-1}\bigr) = 2^{\Omega_d(N)}$.
> 5. **$\mathrm{SYM}_s \circ \mathrm{AND}_{d-1}$**: $s = \Omega_d\!\bigl(\|M_V\|_{\square^d}^{-2}\bigr) = 2^{\Omega_d(N)}$.

---

## 1. Geometry of $H_S$ and Proof of Theorem 1

Let $k = \overline{\mathbb{F}_p}$ ($p \ge 5$), $r := 2^{m - 1}$, and $S = \{s_1, \dots, s_m\} \subset \mathbb{F}_p$ pairwise distinct.

### Step 1 (Coprimality, Kummer Irreducibility, & Affine Smoothness)
Because $n = \#E(\mathbb{F}_p)$ is odd, $E(\mathbb{F}_p)$ has no rational $2$-torsion, so the monic cubic $f(x) = x^3 + ax + b$ has no root in $\mathbb{F}_p$ and is irreducible over $\mathbb{F}_p$. If $f(x + s_i)$ and $f(x + s_j)$ ($i \neq j$) shared a root in $k$, then irreducibility over $\mathbb{F}_p$ and monicity would force $f(x + s_i) = f(x + s_j)$ identically; comparing quadratic coefficients gives $3s_i = 3s_j$ in $\mathbb{F}_p$, impossible since $p \ge 5$ and $s_i \neq s_j$. Hence all $3m$ roots of $\prod_{i=1}^m f(x + s_i)$ in $k$ are pairwise distinct.

For every nonempty subset $J \subseteq \{1, \dots, m\}$, $\prod_{i \in J} f(x + s_i)$ is separable of degree $3|J| \ge 3$ and therefore not a square in $k(x)$. By Kummer theory ($\mathrm{char}(k) \neq 2$), the squareclasses of $f(x + s_1), \dots, f(x + s_m)$ are linearly independent in $k(x)^\times / (k(x)^\times)^2$, so $K_S := k(x)(\sqrt{f(x + s_1)}, \dots, \sqrt{f(x + s_m)})$ is a Galois extension of $k(x)$ of degree $2^m$ with group $(\mathbb{Z}/2\mathbb{Z})^m$. Hence $H_S^\circ$ and its smooth projective normalization $H_S$ are geometrically irreducible. At any point of $H_S^\circ$, pairwise distinctness of roots implies at most one $y_i$ vanishes; if $y_{i_0} = 0$ then $f'(x + s_{i_0}) \neq 0$ and $y_j \neq 0$ for all $j \neq i_0$, so the $m \times (m + 1)$ Jacobian matrix $(-f'(x + s_i) \mid \mathrm{diag}(2y_1, \dots, 2y_m))$ has full rank $m$ everywhere on $H_S^\circ$. Thus $H_S^\circ$ is smooth.

### Step 2 (Exact Structure at Infinity & Genus $g(H_S) = 1 + 3(m - 1) 2^{m - 2}$)
At $x = \infty \in \mathbb{P}^1_x$ with uniformizer $u := x^{-1}$, we have $f(x + s_i) = u^{-3}(1 + 3 s_i u + O(u^2))$. Adjoining $y_1 = \sqrt{f(x + s_1)}$ ramifies with index $e = 2$ (tame since $p \neq 2$), with local uniformizer $z := -(x + s_1)/y_1$ satisfying
$$x + s_1 \;=\; z^{-2} + O(z^2), \qquad y_1 \;=\; -z^{-3} + O(z), \qquad x \;=\; z^{-2} - s_1 + O(z^2).$$
For every $i \in \{2, \dots, m\}$,
$$\frac{f(x + s_i)}{f(x + s_1)} \;=\; \frac{1 + 3 s_i u + O(u^2)}{1 + 3 s_1 u + O(u^2)} \;=\; 1 + 3(s_i - s_1) z^2 + O(z^4) \;\in\; \bigl(\mathbb{F}_p[[z]]^*\bigr)^2$$
has constant term $1$ in the local units and therefore splits completely into two $\mathbb{F}_p$-rational square roots $y_i = \varepsilon_i(-z^{-3} - \frac{3(s_i - s_1)}{2} z^{-1} + O(z))$ ($\varepsilon_i \in \{\pm 1\}$). Thus $\phi : H_S \to \mathbb{P}^1_x$ ($\deg \phi = 2^m$) has exactly $r = 2^m / 2 = 2^{m - 1}$ smooth $\mathbb{F}_p$-rational points $\infty_\varepsilon$ above $x = \infty$ — indexed by the quotient $\{\pm 1\}^m / \{\pm 1\}$ (representing the relative signs of $(y_1, \dots, y_m)$) — each with ramification index $e = 2$. Above each of the $3m$ distinct finite branch points $f(x + s_i) = 0$, only $y_i$ ramifies ($e = 2$), giving $r$ ramification points per root. By Riemann–Hurwitz ($\mathrm{char}(k) \neq 2$, all ramification tame):
$$2 g(H_S) - 2 \;=\; 2^m(-2) + (3m + 1) r \;=\; (3m - 3) r \quad \Longrightarrow \quad g(H_S) \;=\; 1 + 3(m - 1)\, 2^{m - 2}.$$

### Step 3 (Lang-Sheaf Geometric Nontriviality via Sign Involutions)
Fix an auxiliary prime $\ell \neq p$ and $\iota : \overline{\mathbb{Q}}_\ell \hookrightarrow \mathbb{C}$. As in Phase 1 (`PROOF_DRAFT.md`, §2, Step 1; Forey–Fresán–Kowalski §1.5; Deligne SGA 4½; Ngô PCMI §§1.1–1.2; Farashahi et al. §4, Lemma 1), let $\mathcal{L}_\alpha$ on $E$ be the rank-$1$ unramified lisse $\overline{\mathbb{Q}}_\ell$-sheaf obtained by composing the Lang monodromy quotient $\pi_1^{\text{ét}}(E) \twoheadrightarrow E(\mathbb{F}_p)$ ($\mathrm{Frob}_P \mapsto -P$) of the finite étale Lang isogeny $L = F_p - \mathrm{id}_E : E \to E$ (étale of degree $n$ even when $n = p$!) with $\chi_\alpha^{-1}$, so $\mathrm{Tr}(\mathrm{Frob}_P, (\mathcal{L}_\alpha)_{\bar{P}}) = e_n(\alpha k(P))$.

Let $\pi_i : H_S \to E$, $(x, y_1, \dots, y_m) \mapsto (x + s_i, y_i)$ ($i = 1, \dots, m$); since $\deg(\phi : H_S \to \mathbb{P}^1_x) = 2^m$ and $\deg(x : E \to \mathbb{P}^1_x) = 2$, each $\pi_i$ has degree $2^m / 2 = 2^{m - 1}$. Set $\mathcal{L}_{\boldsymbol{\alpha}} := \bigotimes_{i=1}^m \pi_i^*\mathcal{L}_{\alpha_i}$ on $H_S$. Suppose $\boldsymbol{\alpha} \neq \mathbf{0}$ yet $\mathcal{L}_{\boldsymbol{\alpha}}|_{H_{S,k}} \cong \overline{\mathbb{Q}}_\ell$; choose $j$ with $\alpha_j \not\equiv 0 \pmod n$. The birational sign involution $\sigma_j : y_j \mapsto -y_j$ (fixing $x$ and all $y_i$, $i \neq j$) extends uniquely to $\sigma_j \in \mathrm{Aut}_{\mathbb{F}_p}(H_S)$ with $\pi_j \circ \sigma_j = [-1]_E \circ \pi_j$ and $\pi_i \circ \sigma_j = \pi_i$ ($i \neq j$). Then
$$\pi_j^* \mathcal{L}_{2\alpha_j}\big|_{H_{S, k}} \;\cong\; \mathcal{L}_{\boldsymbol{\alpha}} \otimes (\sigma_j^*\mathcal{L}_{\boldsymbol{\alpha}})^\vee \;\cong\; \overline{\mathbb{Q}}_\ell.$$
Because $n$ is an odd prime, $2\alpha_j \not\equiv 0 \pmod n$, so $\chi_{2\alpha_j}^{-1}$ is faithful. Thus the pulled-back Lang torsor $H_{S,k} \times_{E_k, L} E_k \to H_{S,k}$ has trivial geometric monodromy and splits, factoring $\pi_j = L \circ \tilde{\pi}_j$ for a finite morphism $\tilde{\pi}_j : H_{S,k} \to E_k$. Comparing degrees gives $n \mid \deg(\pi_j) = 2^{m - 1}$, impossible for any odd prime $n \ge 3$. Thus $\mathcal{L}_{\boldsymbol{\alpha}}|_{H_{S,k}}$ is geometrically nontrivial whenever $\boldsymbol{\alpha} \neq \mathbf{0}$.

### Step 4 (Exact Local Expansions, Full-Cube Sign Pairing, & GOS Bounds)
- **Case A ($(\xi, \boldsymbol{\eta}) = (0, \mathbf{0})$, $\boldsymbol{\alpha} \neq \mathbf{0}$):** $\mathcal{L}_{\boldsymbol{\alpha}}$ is lisse, rank $1$, punctually pure of weight $0$, and geometrically nontrivial on the entire smooth projective curve $H_S$. Hence $H^0(H_{S,k}, \mathcal{L}_{\boldsymbol{\alpha}}) = H^2(H_{S,k}, \mathcal{L}_{\boldsymbol{\alpha}}) = 0$ and $\dim H^1(H_{S,k}, \mathcal{L}_{\boldsymbol{\alpha}}) = 2g(H_S) - 2 = 3(m - 1) r$. By Grothendieck–Lefschetz and Weil's Riemann Hypothesis, $|\sum_{H_S(\mathbb{F}_p)} \mathrm{Tr}(\mathrm{Frob}_z, \mathcal{L}_{\boldsymbol{\alpha}})| \le 3(m - 1) r\sqrt{p}$. Subtracting the $r$ points at infinity (each mapping to $(O, \dots, O)$ with trace $1$) gives $|B_{\boldsymbol{\alpha}}(S; 0, \mathbf{0})| \le 3(m - 1) r\sqrt{p} + r$.

- **Cases B & C ($(\xi, \boldsymbol{\eta}) \neq (0, \mathbf{0})$):** Put $U := H_S \setminus \{\infty_\varepsilon\} = H_S^\circ$, $h := \xi x + \sum_{i=1}^m \eta_i y_i \in \mathcal{O}(U)$, and $\mathcal{F} := \mathcal{L}_{\boldsymbol{\alpha}}|_U \otimes h^*\mathcal{L}_\psi$ (with the Phase 1 Artin–Schreier monodromy convention $\mathrm{Tr}(\mathrm{Frob}_z, \mathcal{F}_{\bar{z}}) = e_p(h(z)) e_n(\sum \alpha_i k(P_i))$). For any representative sign vector $\varepsilon = (\varepsilon_1, \dots, \varepsilon_m) \in \{\pm 1\}^m$ (using the local uniformizer $z_\varepsilon := \varepsilon_1 z$ so $y_i = -\varepsilon_i z_\varepsilon^{-3} - \frac{3}{2}\varepsilon_i(s_i - s_1) z_\varepsilon^{-1} + O(z_\varepsilon)$ and $x = z_\varepsilon^{-2} - s_1 + O(z_\varepsilon^2)$), the exact local expansion at $\infty_{[\varepsilon]}$ (including the regular constant term $-\xi s_1$) is:
  $$h\big|_{\infty_{[\varepsilon]}} \;=\; -A_\varepsilon\, z_\varepsilon^{-3} + \xi\, z_\varepsilon^{-2} - \frac{3}{2} B_\varepsilon\, z_\varepsilon^{-1} - \xi s_1 + O(z_\varepsilon),$$
  where $A_\varepsilon := \sum_{i=1}^m \varepsilon_i \eta_i$ and $B_\varepsilon := \sum_{i=1}^m \varepsilon_i (s_i - s_1) \eta_i$.
  *(Remark: Genuine principal-part cancellation can occur at individual points at infinity — for example, for $S = (0, a, b, a+b)$, $\boldsymbol{\eta} = (1, -1, -1, 1)$, and $\xi = 0$, both $A_\varepsilon$ and $B_\varepsilon$ vanish at $\varepsilon = (+1, +1, +1, +1)$, making $h$ regular there.)*
  - **Case B ($\boldsymbol{\eta} = \mathbf{0}, \xi \neq 0$):** Every $\infty_{[\varepsilon]}$ has pole order $2$ (coprime to $p \ge 5$), so $\mathrm{Sw}_{\infty_{[\varepsilon]}}(\mathcal{F}) = 2$ for all $r$ points, total Swan $= 2r$.
  - **Case C ($\boldsymbol{\eta} \neq \mathbf{0}$):** Pick $i_0 \in \{1, \dots, m\}$ with $\eta_{i_0} \neq 0$. On the full sign cube $\{\pm 1\}^m$, partition all $2^m$ vectors into $2^{m-1}$ pairs $\{\varepsilon, \varepsilon'\}$ differing only in coordinate $i_0$. Since $A_\varepsilon - A_{\varepsilon'} = \pm 2\eta_{i_0} \neq 0$ (as $p \ge 5$), at least one member of each pair satisfies $A \neq 0$. Simultaneous sign reversal $\varepsilon \mapsto -\varepsilon$ preserves the condition $A_\varepsilon \neq 0$ and commutes with flipping coordinate $i_0$, so quotienting by $\{\pm 1\}$ yields at least $r/2$ points $\infty_{[\varepsilon]}$ where $A_\varepsilon \neq 0$, hence pole order $3$ (coprime to $p \ge 5$). At every point $\infty_{[\varepsilon]}$, the pole order lies in $\{0, 1, 2, 3\}$ (all positive orders coprime to $p \ge 5$), so $\mathrm{Sw}_{\infty_{[\varepsilon]}}(\mathcal{F}) \le 3$ everywhere, $\sum_{[\varepsilon]} \mathrm{Sw}_{\infty_{[\varepsilon]}}(\mathcal{F}) \le 3r$, and $\mathcal{F}$ is wildly ramified at $\ge r/2 \ge 1$ points (the unramified Lang factor cannot cancel wild ramification).
  - In both Cases B and C, wild ramification forces $\mathcal{F}$ to be geometrically nontrivial on $U_k$ (for **all** $\boldsymbol{\alpha}$, including $\mathbf{0}$), so $H^0_c(U_k, \mathcal{F}) = H^2_c(U_k, \mathcal{F}) = 0$. By the **Grothendieck–Ogg–Shafarevich formula** (Grothendieck, written up by I. Bucur, SGA 5, Exposé X, Thm. 7.1; see also Raynaud, *Séminaire Bourbaki*, Exp. 286, and Ngô, PCMI, §1.3):
    $$\dim H^1_c(U_k, \mathcal{F}) \;=\; -\chi_c(U_k, \mathcal{F}) \;=\; \bigl(2g(H_S) - 2 + r\bigr) + \sum_{[\varepsilon]} \mathrm{Sw}_{\infty_{[\varepsilon]}}(\mathcal{F}) \;=\; (3m - 2) r + \sum_{[\varepsilon]} \mathrm{Sw}_{\infty_{[\varepsilon]}}(\mathcal{F}),$$
    which equals $3mr$ in Case B and is $\le (3m + 1)r$ in Case C. Because $\mathcal{F}$ is punctually pure of weight $0$, Deligne's *Weil II* (Thm. 3.3.1) guarantees that every eigenvalue of $\mathrm{Frob}_p$ on $H^1_c(U_k, \mathcal{F})$ has weight $\le 1$ (modulus $\le \sqrt{p}$ — including weight-$0$ contributions from any removed points $\infty_{[\varepsilon]}$ where $h$ happens to be regular). Grothendieck–Lefschetz immediately yields Theorem 1. $\square$

---

## 2. Proof of Theorem 2 ($m$-Shift Correlations & Optimal Gowers $U^d$ Norm)

### Proof of Part (1) (Exact $2^m$-Lift Cancellation)
Since $n$ is odd, every valid $m$-tuple $(x + s_1, \dots, x + s_m) \in V^m$ lifts to exactly $2^m$ points $(\pm P_1, \dots, \pm P_m) \in H_S^\circ(\mathbb{F}_p)$. Both canonical parity lifts — $v_{\min}(k(\pm P_i)) = g_{\min}(x + s_i)$ and $w(y(\pm P_i))(-1)^{k(\pm P_i)} = g_{\mathrm{ev}}(x + s_i)$ (where $w(0) = 0, w(y) = (-1)^y$ for $y \neq 0$) — are invariant under independent sign flips on each coordinate. Hence for every $\xi \in \mathbb{F}_p$:
$$T_{\min}(S, \xi) \;:=\; \sum_{x \in \mathbb{F}_p} e_p(\xi x) \prod_{i=1}^m g_{\min}(x + s_i) \;=\; \frac{1}{2^m} \sum_{\boldsymbol{\alpha} \in (\mathbb{Z}/n\mathbb{Z})^m} \Bigl(\prod_{i=1}^m d_{\alpha_i}(n)\Bigr) B_{\boldsymbol{\alpha}}(S; \xi, \mathbf{0}),$$
$$T_{\mathrm{ev}}(S, \xi) \;:=\; \sum_{x \in \mathbb{F}_p} e_p(\xi x) \prod_{i=1}^m g_{\mathrm{ev}}(x + s_i) \;=\; \frac{1}{2^m} \sum_{\boldsymbol{\eta} \in (\mathbb{F}_p^*)^m} \sum_{\boldsymbol{\alpha} \in ((\mathbb{Z}/n\mathbb{Z})^*)^m} \Bigl(\prod_{i=1}^m c_{\eta_i}(p) c_{\alpha_i}(n)\Bigr) B_{\boldsymbol{\alpha}}(S; \xi, \boldsymbol{\eta}).$$
Applying Theorem 1 and Phase 1 Lemma 3.1 ($\|c(m)\|_1 \le L_c(m)$, $\|d(n)\|_1 \le L_d(n)$, $|d_0(n)| \le 2/n$), note that $r / 2^m = 1/2$ cancels $r = 2^{m-1}$ identically!
- For $g_{\min}$ at $\xi \neq 0$: $|T_{\min}(S, \xi)| \le \frac{3mr}{2^m}\sqrt{p}\, L_d(n)^m = \frac{3m}{2}\sqrt{p}\, L_d(n)^m$.
- For $g_{\min}$ at $\xi = 0$: since $\pi_1 : H_S^\circ(\mathbb{F}_p) \to E(\mathbb{F}_p) \setminus \{O\}$ has fibers of size $\le 2^{m-1}$, $|H_S^\circ(\mathbb{F}_p)| \le 2^{m-1}(n - 1)$, so the $\boldsymbol{\alpha} = \mathbf{0}$ term contributes at most $2^{-m}(2/n)^m 2^{m-1}(n - 1) < (2/n)^{m - 1}$. All $\boldsymbol{\alpha} \neq \mathbf{0}$ terms give at most $\frac{3(m-1)\sqrt{p} + 1}{2} L_d(n)^m$.
- For $g_{\mathrm{ev}}$ at all $\xi \in \mathbb{F}_p$: every term has $\boldsymbol{\eta} \neq \mathbf{0}$, so $|T_{\mathrm{ev}}(S, \xi)| \le \frac{(3m + 1)r}{2^m}\sqrt{p}\, L_c(p)^m L_c(n)^m = \frac{3m + 1}{2}\sqrt{p}\, L_c(p)^m L_c(n)^m$.

Completing to any interval $I \subseteq \mathbb{F}_p$ via Phase 1 Lemma 3.1(4) (or via the frequency-split bound Lemma 3.1(5) with $R = Z / 4$ when $|I| = 2^N / Z$, $4 \le Z \le 2^{N - 1}$) separates $\xi = 0$ (weight $|I|/p$) from $\xi \neq 0$ (weight $\le P_{\mathrm{off}}(p)$ resp. $P_{\mathrm{off}}^*(p, Z)$), yielding Part (1).

### Proof of Part (2) (Gowers $U^d$ Norm & Tightness)
For a real-valued zero-extended $g : \mathbb{F}_p \to \{-1, 0, +1\}$, put $D_{\mathbf{h}}(x) := \prod_{\omega \in \{0, 1\}^{d-1}} g(x + \omega \cdot \mathbf{h})$ for $\mathbf{h} = (h_1, \dots, h_{d-1}) \in \mathbb{F}_p^{d-1}$. By the bijective change of variables $(x, h_d) \mapsto (x, x + h_d)$ on $\mathbb{F}_p^2$,
$$\|g\|_{U^d}^{2^d} \;=\; \mathbb{E}_{\mathbf{h}, x, h_d}\bigl[D_{\mathbf{h}}(x)\, D_{\mathbf{h}}(x + h_d)\bigr] \;=\; \mathbb{E}_{\mathbf{h} \in \mathbb{F}_p^{d-1}}\Bigl[\bigl|\mathbb{E}_{x \in \mathbb{F}_p} D_{\mathbf{h}}(x)\bigr|^2\Bigr].$$
Two shifts $\omega \cdot \mathbf{h}$ and $\omega' \cdot \mathbf{h}$ ($\omega \neq \omega'$) collide iff $(\omega - \omega') \cdot \mathbf{h} = 0$, i.e., $\mathbf{h}$ lies on one of the $(3^{d-1} - 1)/2$ distinct hyperplanes defined by nonzero vectors in $\{-1, 0, 1\}^{d-1}$ up to sign (giving collision probability $\le (3^{d-1} - 1)/(2p)$; exact values $1/p$ for $d = 2$, $1 - (p-1)(p-3)/p^2$ for $d = 3$, $1 - (p-1)(p-5)(p-7)/p^3$ for $d = 4$). On every non-colliding $\mathbf{h}$, all $m = 2^{d-1}$ shifts are distinct, so Part (1) at $\xi = 0$ gives $|\mathbb{E}_x D_{\mathbf{h}}(x)| = O_d(p^{-1/2} (\log p)^{am})$ ($a = 1$ for $g_{\min}$, $a = 2$ for $g_{\mathrm{ev}}$). Squaring and adding the collision bound yields
$$\|g\|_{U^d}^{2^d} \;\le\; \frac{3^{d-1} - 1}{2p} + O_d\!\left(\frac{(\log p)^{2am}}{p}\right) \;=\; O_d\!\left(\frac{(\log p)^{a \cdot 2^d}}{p}\right),$$
and taking the $2^d$-th root gives $\|g\|_{U^d} = O_d(p^{-1/2^d} \log^a p)$ with logarithmic power independent of $d$.

**Unconditional matching lower bound:** Keeping only the $h_d = 0$ slice in the Gowers recursion gives $\|g\|_{U^d}^{2^d} \ge p^{-1} \|g^2\|_{U^{d-1}}^{2^{d-1}} = p^{-1} \|\mathbf{1}_V\|_{U^{d-1}}^{2^{d-1}} \ge p^{-1} \rho^{2^{d-1}}$ (by monotonicity of Gowers norms, $\|\mathbf{1}_V\|_{U^{d-1}} \ge \|\mathbf{1}_V\|_{U^1} = \rho := |V|/p$), so $\|g\|_{U^d} \ge p^{-1/2^d} \rho^{1/2}$ with $\rho = \frac{1}{2} + O(p^{-1/2})$. $\square$

---

## 3. Proof of Theorem 3 (Mixed-Radix Box Norm & Arbitrary-Extension Circuit Transfer)

### Step 1 (Mixed-Radix $d$-Way Box Norm $\|M_V\|_{\square^d}$)
Write $N = \lfloor \log_2 p \rfloor = b_1 + b_2 + \dots + b_d$ with $X_j = 2^{b_j}$, $X_1 X_2 \cdots X_d = 2^N < p$, and set $X_2 = \dots = X_d = Y = 2^b$ ($b \ge 2$), $Z := Y^{d-1} = 2^{(d-1)b} \le 2^{N - 1}$, $X_1 = 2^N / Z < p / Z$. By definition of the $d$-way box norm (Viola–Wigderson, Lemma 3.4; generalized verbatim from [SecpU3Ptf2Floor.lean:8133](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/SecpU3Ptf2Floor.lean#L8133)):
$$\|M_V\|_{\square^d}^{2^d} \;=\; \mathbb{E}_{u_2^{(0)}, u_2^{(1)}, \dots, u_d^{(0)}, u_d^{(1)}} \left|\frac{1}{X_1} \sum_{u_1 = 0}^{X_1 - 1} \prod_{\epsilon \in \{0, 1\}^{d-1}} M_V\!\left(u_1, u_2^{(\epsilon_2)}, \dots, u_d^{(\epsilon_d)}\right)\right|^2.$$
- **Diagonal tuples** ($\exists j \in \{2, \dots, d\}$ with $u_j^{(0)} = u_j^{(1)}$): exact probability $1 - \prod_{j=2}^d (1 - X_j^{-1}) = 1 - (1 - Y^{-1})^{d-1} \le (d - 1)/Y$, each inner average having modulus $\le 1$.
- **Non-diagonal tuples** ($u_j^{(0)} \neq u_j^{(1)}$ for all $j = 2, \dots, d$): the $m = 2^{d-1}$ shifts $s_\epsilon := \sum_{j=2}^d (\prod_{i=1}^{j-1} X_i) u_j^{(\epsilon_j)}$ all satisfy $0 \le s_\epsilon \le 2^N - X_1 < p$ and have distinct mixed-radix digits, hence are **pairwise distinct** in $\mathbb{F}_p$. Applying Theorem 2(1) to the inner sum over $I = [0, X_1)$ (with frequency-split $P_{\mathrm{off}}^*(p, Z)$) gives
  $$\|M_V\|_{\square^d}^{2^d} \;\le\; \frac{d - 1}{Y} + \frac{C_m^2\, p\, (\log p)^{2\kappa_m}}{X_1^2},$$
  where $\kappa_m = m + 1$ ($g_{\min}$) or $2m + 1$ ($g_{\mathrm{ev}}$). Substituting $X_1 = 2^N / Y^{d-1} \asymp p / Y^{d-1}$ and choosing $Y = 2^b \asymp p^{\frac{1}{2d-1}}(\log p)^{-\frac{2\kappa_m}{2d-1}}$ balances the two terms at $O_d(p^{-\frac{1}{2d-1}} (\log p)^{\frac{2\kappa_m}{2d-1}})$, and taking the $2^d$-th root gives $\|M_V\|_{\square^d} = O_d(p^{-\frac{1}{(2d-1)2^d}} (\log p)^{\frac{2\kappa_m}{(2d-1)2^d}})$.

*(Notation remark: Applying the same argument to the **signed** quadratic character $\chi_V(x) := \chi_p(f(x)) = 2\mathbf{1}_V(x) - 1 \in \{-1, +1\}$ yields $\|\chi_V\|_{\square^d} = O_d(p^{-\frac{1}{(2d-1)2^d}} \mathrm{polylog}\, p)$ for all odd-prime-order curves $p \ge 5$ via Lemma 1.1; this fails for the ordinary $\{0, 1\}$-indicator $\mathbf{1}_V$, whose box norm is always at least its density $\rho_N$.)*

### Step 2 (Cylinder Correlation & Signed-Margin + Bias Transfer for Arbitrary Extensions)
Let $B := \|M_V\|_{\square^d}$, $\rho_N := |V \cap [0, 2^N)| / 2^N = \frac{1}{2} - O(p^{-1/2}\log p)$, and $\delta := |\mathbb{E}_{x \in [0, 2^N)} M_V(x)| = O(p^{-1/2}\log^3 p)$ (Phase 1 Theorem 1(3)). For **every** total Boolean extension $F : \{0, 1\}^N \to \{0, 1\}$ satisfying $(-1)^{F(x)} = g(x)$ on $V_N = V \cap [0, 2^N)$:
$$\mathbb{E}_{x \in [0, 2^N)}\bigl[M_V(x)\, (-1)^{F(x)}\bigr] \;=\; \frac{1}{2^N} \sum_{x \in V_N} g(x)^2 \;=\; \rho_N,$$
automatically zeroing out all don't-care outputs on invalid $x \notin V_N$. By repeated Cauchy–Schwarz (Viola–Wigderson, Lemma 3.4), every bounded cylinder product satisfies $|\mathbb{E}[M_V(x) \prod_{j=1}^d u_j(x_{-j})]| \le B$.

1. **Deterministic $d$-party NOF ($c$ bits on the mixed-radix partition):** The protocol partitions $\prod_{j=1}^d [0, X_j)$ into at most $2^c$ monochromatic cylinder intersections, so $\rho_N = |\mathbb{E}[M_V \cdot (-1)^F]| \le 2^c B$, forcing $c \ge \lceil \log_2(\rho_N / B) \rceil = \Omega_d(N)$ (exponentially many transcript leaves $2^c$).
2. **Signed-margin + bias inequality for $\mathrm{MAJ}_s \circ \mathcal{G}$ (arbitrary integer threshold $\theta \in \mathbb{Z}$; generalizing [SecpU3Ptf2Floor.lean:7636](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/SecpU3Ptf2Floor.lean#L7636)):**  
   Suppose $C(x) = \mathbf{1}\bigl[\sum_{j=1}^s h_j(x) \ge \theta\bigr]$ ($h_j \in \mathcal{G} : \{0, 1\}^N \to \{0, 1\}$) agrees with $F$ on $V_N$, where every $h \in \mathcal{G}$ satisfies $|\mathbb{E}[M_V \cdot (-1)^h]| \le K B$. Note that if $\theta \le 0$ or $\theta > s$ then $C$ is constant on $\{0, 1\}^N$, forcing $\rho_N = |\mathbb{E}[M_V \cdot (\pm 1)]| = \delta$, impossible once $\rho_N > \delta$. Thus $1 \le \theta \le s$, so $|2\theta - 1 - s| \le s - 1 < s + 1$ (indeed $|2\theta - 1 - s| \le s + 1$ for all $0 \le \theta \le s + 1$). Encoding $h_j(x) = \frac{1 - (-1)^{h_j(x)}}{2}$ gives, on every $x \in V_N$, the integer margin inequality
   $$1 \;\le\; (-1)^{C(x)} \Bigl((2\theta - 1 - s) + \sum_{j=1}^s (-1)^{h_j(x)}\Bigr) \;=\; g(x)\Bigl((2\theta - 1 - s) + \sum_{j=1}^s (-1)^{h_j(x)}\Bigr).$$
   Averaging over $x \in [0, 2^N)$ (summing over $V_N$ and noting $M_V = 0$ outside $V_N$) yields
   $$\rho_N \;\le\; (2\theta - 1 - s)\, \mathbb{E}[M_V] + \sum_{j=1}^s \mathbb{E}\bigl[M_V \cdot (-1)^{h_j}\bigr] \;\le\; s K B + (s + 1)\delta,$$
   and hence, whenever $\rho_N > \delta$:
   $$s \;\ge\; \left\lceil \frac{\rho_N - \delta}{K B + \delta} \right\rceil.$$
   Specializing $\mathcal{G}$ yields all three majority bounds:
   - **$\mathrm{Poly}_{d-1}(\mathbb{F}_2)$:** Every degree-$(d-1)$ polynomial over $\mathbb{F}_2$ splits into $d$ cylinders ($P = \sum_{j=1}^d Q_j(x_{-j})$), so $(-1)^P = \prod_{j=1}^d (-1)^{Q_j(x_{-j})}$ gives $K = 1$.
   - **$\mathrm{IntPTF}_{d-1}^W$:** Writing $P(x) = \sum_{j=1}^d Q_j(x_{-j}) \in [-W, W]$ and expanding the step function periodically with period $4W + 2$ (`SecpU3Ptf2Floor.lean:6321`, independent of $d$!) factors each odd-harmonic Fourier mode into $d$ unit-modulus cylinders, giving $K = \frac{2}{\pi}\ln(4W + 1) + \frac{3}{2}$.
   - **$\mathrm{RealPTF}_{d-1}$:** Applying Muroga–Hadamard rounding on the $D := \sum_{r=1}^{d-1} \binom{N}{r} = O_d(N^{d-1})$ non-constant degree-$\le (d-1)$ Boolean monomials yields an equivalent integer-weight $\mathrm{IntPTF}_{d-1}^W$ with $W \le \mathrm{murogaWeightBound}(D) \le D (D+1)^{(D+1)/2} 2^{-D}$, so $\ln(4W + 1) \le \ln(5D) + \frac{D+1}{2}\ln(D+1) - D\ln 2 = O_d(N^{d-1}\log N)$, giving $K = O_d(N^{d-1}\log N)$ and $s = 2^{\Omega_d(N)}$.
3. **$\mathrm{SYM}_s \circ \mathrm{AND}_{d-1}$:** Expanding any symmetric function $f(\sum_{j=1}^s h_j(x))$ on $\mathbb{Z}/(s + 1)\mathbb{Z}$ via discrete Fourier transform (each character $e_{s+1}(r \sum h_j) = \prod_{j=1}^s e_{s+1}(r h_j)$ factors into $d$ cylinders since each $\mathrm{AND}_{d-1}$ misses at least one chunk!) and applying Cauchy–Schwarz + Parseval gives $\rho_N \le \sqrt{s + 1}\, B$, so $s \ge \lceil (\rho_N / B)^2 \rceil - 1 = 2^{\Omega_d(N)}$. $\square$

---

## 4. Exact Rational-Enclosure Certified Concrete Tables & Numerical Audit (`exp8_single_key_u3_lang_sheaf.py`)

### 4.1 Exact Directed-Rounding `fractions.Fraction` Certified Tables (Frequency-Split $P_{\mathrm{off}}^*(p, Y^{d-1})$)
Every certified inequality and integer floor below holds simultaneously for **every** odd-prime-order smooth Weierstrass curve of the given prime bit-length ($2^N < p < 2^{N+1}$, $N = \text{bits} - 1$, Hasse upper bound on $n$) and **every** single fixed generator $G$, certified via exact directed-rounding rational enclosures (`fractions.Fraction`, Machin $\pi$, $\mathrm{artanh}(1/3)$ $\ln 2$, relative-precision directed `isqrt`, exact density $\rho_N$ and bias $\delta$, ceiling integer lower bounds, upward-rounded upper-bound exponents, downward-rounded lower-bound exponents; candidate split selection and display-only decimal formatting use floats, and `—` indicates no nontrivial bound $> 1$):

**Table 1 — Single-Key 3-Way Box Norm $\|M_V\|_{\square^3}$ ($m = 4$, `PTF_2` / `3-NOF`) for $g_{\min}$:**

| Field bits | Actual $N$ | Split $(b_1, b_2, b_3)$ | $\|M_V\|_{\square^3} \le$ | **3-NOF $c \ge$** | **`MAJ ∘ Poly_2` $\ge$** | **`MAJ ∘ IntPTF_2` ($W=N^2$) $\ge$** | **`MAJ ∘ RealPTF_2` $\ge$** |
|---:|---:|---:|---:|---:|---:|---:|---:|
| **`256`** (`secp256k1` scale) | `255` | `(183, 36, 36)` | `2^{-4.34}` | **`4`** | **`11`** | **`2`** | — |
| **`384`** (`P-384` scale) | `383` | `(263, 60, 60)` | `2^{-7.36}` | **`7`** | **`83`** | **`9`** | — |
| **`521`** (`P-521` scale) | `520` | `(346, 87, 87)` | `2^{-10.71}` | **`10`** | **`844`** | **`82`** | — |
| **`768`** | `767` | `(497, 135, 135)` | `2^{-16.73}` | **`16`** | **`54,685`** | **`5,045`** | — |
| **`1024`** | `1023` | `(651, 186, 186)` | `2^{-23.04}` | **`23`** | **`4,333,319`** | **`386,672`** | **`3`** |
| **`1536`** | `1535` | `(961, 287, 287)` | `2^{-35.71}` | **`35`** | **`2^{34.71}`** | **`2^{31.16}`** | **`5,956`** |
| **`2048`** | `2047` | `(1269, 389, 389)` | `2^{-48.37}` | **`48`** | **`2^{47.37}`** | **`2^{43.77}`** | **`20,759,670`** |

**Table 2 — Single-Key BIP-340 Even-$y$ ($g_{\mathrm{ev}}$, 3-Way) & Minimum-Rep 4-Way ($m = 8$, `PTF_3` / `4-NOF`):**

| Field bits | Actual $N$ | $g_{\mathrm{ev}}$ $\|M_V\|_{\square^3} \le$ | $g_{\mathrm{ev}}$ **3-NOF** | $g_{\mathrm{ev}}$ **`MAJ ∘ Poly_2`** | $g_{\mathrm{ev}}$ **`MAJ ∘ IntPTF_2`** | $g_{\mathrm{ev}}$ **`MAJ ∘ RealPTF_2`** | $g_{\min}$ **4-NOF** | $g_{\min}$ **`MAJ ∘ Poly_3`** |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`256`** | `255` | `2^{-2.96}` | **`2`** | **`4`** | — | — | `0` | — |
| **`384`** | `383` | `2^{-5.87}` | **`5`** | **`30`** | **`3`** | — | — | — |
| **`521`** | `520` | `2^{-9.11}` | **`9`** | **`278`** | **`27`** | — | **`3`** | **`5`** |
| **`768`** | `767` | `2^{-15.06}` | **`15`** | **`17,140`** | **`1,582`** | — | — | — |
| **`1024`** | `1023` | `2^{-21.24}` | **`21`** | **`1,245,280`** | **`111,119`** | — | **`7`** | **`92`** |
| **`1536`** | `1535` | `2^{-33.82}` | **`33`** | **`2^{32.82}`** | **`2^{29.27}`** | **`1,607`** | — | — |
| **`2048`** | `2047` | `2^{-46.43}` | **`46`** | **`2^{45.43}`** | **`2^{41.83}`** | **`5,401,487`** | **`16`** | **`46,846`** |
| **`4096`** | `4095` | — | — | — | — | — | **`34`** | **`2^{33.64}`** |

*Exact certified $\mathrm{MAJ}_s \circ \mathrm{RealPTF}_2$ ($s \ge 2$) crossover thresholds (with $P_{\mathrm{off}}^*$): **$972$ bits** ($N = 971$) for $g_{\min}$ and **$1055$ bits** ($N = 1054$) for $g_{\mathrm{ev}}$ (without $P_{\mathrm{off}}^*$, **$974$** and **$1057$** bits).*

### 4.2 Empirical Verification Summary (`exp8_single_key_u3_lang_sheaf.py`, `0.56s`)
1. **Non-vacuous large-prime GOS test ($p = 65537$, $E : y^2 = x^3 - 3x + 4$, $n = 65851$, $G = (0, 2)$):** Across three shift configurations having $68{,}256$, $64{,}400$, and $66{,}896$ affine points (trivial triangle bound $\approx 251\sqrt{p}$–$267\sqrt{p} \gg 104\sqrt{p}$), $720$ modes — explicitly including the full principal-part cancellation twist $\boldsymbol{\eta} = (1, -1, -1, 1), \xi = 0$ — gave $\max |B|/\sqrt{p} = 5.2373 \le 104$, **zero violations**.
2. **Small-curve 4D-FFT & Hasse–Weil checks:** $1{,}542{,}260$ modes on nonempty $H_{a,b}$ curves ($1{,}728{,}030$ including empty $(13, 7)$ and $(19, 13)$) plus all $4{,}156$ distinct-shift curves $H_{a,b}$ on $p = 29, 43, 67$ ($\max |\#H_{a,b} - (p + 1)|/\sqrt{p} = 14.172 \le 74$): **zero violations**.
3. **Exact single-key Gowers $\|g\|_{U^3}$ on $\mathbb{F}_p$ ($p = 17..139$, fixed distinct-shift mask $b \notin \{0, a, -a\}$):** $\|g_{\min}\|_{U^3}\cdot p^{1/8} \in [0.679, 0.875]$ (observed min $\approx 0.6796$), $\|g_{\mathrm{ev}}\|_{U^3}\cdot p^{1/8} \in [0.675, 0.875]$; at $p = 67, n = 79$, exact distinct 4-shift maxima are approximately $0.855\sqrt{p}$ ($g_{\min}$) and $1.222\sqrt{p}$ ($g_{\mathrm{ev}}$).

---

## 5. Honest Scope, Walls, & Prior Art Attribution

### 5.1 Relation to Fouvry–Kowalski–Michel (2012/2014) & Recent Literature
- **Fouvry–Kowalski–Michel (*An inverse theorem for Gowers norms of trace functions over prime fields*, arXiv:1211.3282, Cor. 1.4 & Thm. 4.1):** This is the primary existing analytic precedent for Theorem 2(2). Pushing forward $\mathcal{L}_\alpha \otimes \mathcal{L}_{\psi(\eta y)}$ along the degree-$2$ abscissa map $x : E \to \mathbb{P}^1_x$ yields a bounded-conductor rank-$2$ middle-extension sheaf $x_*(\mathcal{L}_\alpha \otimes \mathcal{L}_{\psi(\eta y)})$, which is geometrically irreducible for $\alpha \neq 0, \eta = 0$ (by odd $n$) and for $\eta \neq 0$ (by wild ramification) and hence not a rank-$1$ polynomial Artin–Schreier sheaf. Fouvry–Kowalski–Michel therefore already implies complete-field $O_d(p^{-1/2^d})$ Gowers $U^d$ cancellation per Fourier mode for $p > d$, yielding Theorem 2(2) via the Fourier triangle inequality.
- **Precise contribution of this work:** Our direct multi-shift curve proof (Theorem 1) establishes **explicit, uniform constants** ($\frac{3m}{2}, \frac{3m+1}{2}$) valid for **all** primes $p \ge 5$ (without $p > d$ or implicit monodromy constants) and **incomplete multi-shift interval correlations** (Theorem 2(1)), which the abstract complete-field Gowers bound alone does not provide — directly enabling the mixed-radix $d$-way box norm $\|M_V\|_{\square^d}$ and explicit fixed-generator cryptographic circuit lower bounds of Theorem 3 and Tables 1–2.
- **Other related work:** Farashahi–Fouque–Shparlinski–Tibouchi–Voloch (*Indifferentiable Deterministic Hashing*, §4), Viola–Wigderson (*Norms, XOR Lemmas, and Lower Bounds for Polynomials and Protocols*, 2008, Lemma 3.4), Bulgaru (Hexagon `2612.01188`, filtered addition tables), RIST (Dec 2026 ECDLP complexity audit, §7.2, Gowers behavior on the scalar orbit), and Sulmone (Hexagon `2612.00647`, elliptic interval additive energies). Absence of an exact published match for the combined fixed-generator canonical raw-$x$ parity + circuit theorem does not establish priority.

### 5.2 Honest Scope & Structural Walls
1. **Model & input scope:** Theorem 3 concerns only the two canonical **raw affine $x$-coordinate** parity lifts ($g_{\min}$ and $g_{\mathrm{ev}}$); raw scalar parity is not a function of $x$ alone. Deterministic $d$-NOF gives linear communication complexity ($\Omega_d(N)$ bits, exponentially many transcript leaves) on the specified mixed-radix bit partition. No general ECDLP hardness or unrestricted Boolean circuit lower bound is claimed.
2. **Anomalous curves ($n = p$):** Because $L = F_p - \mathrm{id}_E$ stays étale when $n = p$ and $n \nmid 2^{m-1}$ holds for every odd prime $n$, Theorems 1–3 hold equally on anomalous prime-order curves ($n = p$) in raw $x$-coordinates; they do not separate $n \neq p$ from $n = p$ on raw $x$-bits.
3. **Degree-growth / depth-3 `TC⁰` Wall:** Because the box-norm exponent $\frac{1}{(2d-1)2^d}$ decays exponentially in $d$, Theorem 3 yields exponential lower bounds for every **fixed constant degree** $d - 1 = O(1)$, not for unbounded-degree `MAJ ∘ MAJ ∘ LTF` (depth-3 `TC⁰`) or superlogarithmic-party NOF.
