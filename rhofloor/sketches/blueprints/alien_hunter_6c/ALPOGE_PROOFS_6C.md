# ALPOGE_PROOFS_6C — Technical Archaeology, Verbatim Statements, Complexity Derivations & Rule #0 Autopsy

Detailed technical companion to `ALIEN_HUNT_6C.md` and `probe_alien6c.py`.

All file paths inside `/tmp/alpoge_src/unpacked/Arithmetic/` and `/tmp/alpoge_shop/` were inspected read-only; zero files outside `/home/futurepaul/dev/bitcoinmath-wt-alien6c` were touched and zero `lean`/`lake` processes were run.

---

## 1. Corpus Overview & Structural Discovery

Drew Sutherland's independent verification (`/tmp/alpoge_shop/index.html`, updated `2026-12-14 16:28 UTC`) confirms that the **15 Lean `v4.34.1` projects** (`100,327` modules, `14,577,554` LOC on Mathlib commit `d13f23b7`) prove all **41 standalone statements** in `/tmp/alpoge_shop/statements/statements_only/*.lean` using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and that Sutherland's standalone bridges (`/tmp/alpoge_shop/ERHBridge.lean` and `/tmp/alpoge_shop/ABCBridge.lean`) prove that `ExtendedRiemannHypothesis.Statement` and `AbcInequalityRationals.Statement` imply the corresponding Formal Conjectures statements.

A key structural feature of the source tarballs is **full identifier anonymization**: module files are named `src/P/M#####.lean` (and `src/Q/M#####.lean`), and internal theorem/definition names are obfuscated (`w######`, `v######`), while Lean types, Mathlib constants, arithmetic expressions, proof tactics, and the import DAG remain completely unobfuscated. By tracing backwards from `src/Statements/*Proved*.lean`, we reconstructed the complete mathematical proof spines of all four target engines — and discovered that **all 15/15 projects contain the exact same root file `src/P/M32970.lean`** (`w747749` crossing tensor / `w026558` mod-$\mathbb{Z}$ planar 4-cycle non-compressibility).

---

## 2. Exact Proof-Engine Archaeology (File-by-File Spine Traces)

### 2.1 Universal Root Engine (`P/M48715` $\to$ `P/M04558` $\to$ `P/M32970` $\to$ `P/M59042` $\to$ `P/M32461`)

Every one of the 15 projects builds the following 5-layer tower before branching into analytic number theory or Diophantine geometry:

1. **Odd-Determinant Mod-$\mathbb{Z}$ Approximate-Rank Bound (`project-zeros/src/P/M48715.lean:160-220`, re-exported as `w522606` in `P/M02841.lean:132-135`):**
   - Let $A \in \mathbb{Q}^{X \times X}$ satisfy $|A_{xy}| \le 2^h$ and $\exists Z_{xy} \in \mathbb{Z}$ with $|\frac{1}{2}\mathbf{1}_{x=y} - A_{xy} - Z_{xy}| \le \frac{1}{16|X|}$ (predicate `w217070` in `P/M24896.lean:32`).
   - Setting $E_{xy} = \frac{1}{2}\mathbf{1}_{x=y} - A_{xy} - Z_{xy}$, we have $A + E = \frac{1}{2}(I - 2Z)$. Since $\det(I - 2Z) \equiv \det(I) = 1 \pmod{2}$, `w761184` yields $|\det(I - 2Z)| \ge 1$, hence $|\det(A + E)| \ge 2^{-|X|}$ (`P/M48715.lean:170-183`).
   - Meanwhile, `w214486` expands $\det(A + E)$ by multilinearity over subsets of columns choosing at most $r = \operatorname{rank}_{\mathbb{Q}}(A)$ columns from $A$ (any $> r$ columns of $A$ are linearly dependent!), yielding:
     $$2^{-|X|} \le |\det(A+E)| \le 2^{|X|}|X|!\,\varepsilon^{|X|}(2^h / \varepsilon)^r \le (2|X|\varepsilon)^{|X|}(2^h/\varepsilon)^r = 8^{-|X|}(2^h \cdot 16|X|)^r.$$
   - Multiplying by $8^{|X|}$ gives $4^{|X|} \le (2^h \cdot 16|X|)^r \le 2^{(h + \lfloor\log_2|X|\rfloor + 5)r}$, proving **`w056803`**:
     $$|X| \le \operatorname{rank}_{\mathbb{Q}}(A) \cdot \bigl(h + \lfloor \log_2 |X| \rfloor + 8\bigr).$$

2. **Self-Referential Universal Factor-Graph Diagonalization (`P/M77116.lean:15-59`, `P/M24896.lean:11-78`, `P/M04558.lean:63-160`, `P/M76981.lean:104-154`, `P/M22157.lean:18-52`):**
   - `P/M77116.lean:41-45` defines **`w851932`**, a translation-invariant local factor-graph / `#P` partition-function model over $\mathbb{F}_2^T$ with values in the Laurent/dyadic monoid algebra `w654877 = AddMonoidAlgebra ℤ (ℕ →₀ ℤ)` (`P/M24896.lean:12`):
     $$\Theta(x) = \sum_{u : \mathbb{F}_2^T \to A \to F} \prod_{g \in \mathbb{F}_2^T} \prod_{c} \mathrm{rel}_c\bigl(x(g + \delta_{c,t}),\, u(g + \delta_{c,t})\bigr).$$
   - `P/M37296.lean:28-67` & `P/M95262.lean:27-40` prove that if **`¬ w026558`**, then both **`w499401`** (exponential mod-$\mathbb{Z}$ compression of the crossing tensor into $2^{n/\rho}$ planar 4-cycles) AND **`w159696`** (mod-$\mathbb{Z}$ compression of arbitrary hypercube permutations $\pi \in \mathrm{Sym}(\mathbb{F}_2^k)$ into local low-bond tensor networks) hold.
   - `P/M22157.lean:18-52` (`v211985`) uses `w499401` + `w159696` to compress any small translation-invariant factor graph `f` into low bipartition cut-rank (`v468098` in `P/M02841.lean:181`, passing hypothesis `w542889` into `P/M04558.lean:110-160` `w400053`).
   - `P/M04558.lean:63-87` (`w655722.w917690`) constructs a **universal self-referential factor graph `U`** inside the same size class `w851932` that simulates any compressed representation `w682678` shifted by $+\frac{1}{2}\mathbf{1}_{x_L = x_R}$ (`v777704 (xl = w804753) / 2`). Feeding `U` into its own compressor (`w542889 U hU`) and telescoping via `w341364` (`P/M76981.lean:104-128`) produces a low-rank rational matrix `A` approximating $\frac{1}{2}I \pmod{\mathbb{Z}}$, contradicting `w415100` (`w522606` / `w056803`). Thus `P/M91195.lean:9-11` (`w423685`) closes **`w026558`** unconditionally!

3. **Crossing-Tensor Mod-$\mathbb{Z}$ Non-Compressibility (`*/src/P/M32970.lean:11-35`):**
   - `w747749 N x := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0` on `Fin 4 → Fin (2^N)`.
   - `w737099 N` is a planar 4-cycle `SignType` (`{-1, 0, +1}`) tensor network with perimeter bond dimensions $2^p, 2^{N-p}, 2^p, 2^{N-p}$ normalized by $2^{-h}$.
   - `w026558`: $\exists \delta > 0, C \in \mathbb{N}$ such that for infinitely many $N$, NO $J \le 2^{\delta N}$ planar 4-cycles approximate $2^{-CN}\cdot\mathrm{w747749}_N \pmod{\mathbb{Z}}$ within $2^{-2CN}$.

4. **Euclidean Strassen Asymptotic Spectrum + $p$-Adic Liouville Functional (`P/M64375`, `P/M82827`, `P/M20778`, `P/M59938`, `P/M56687`, `P/M59042`):**
   - `P/M64375.lean:102-157` defines rational multilinear tensors placed in a metric space `w048932 P`, asymptotic mod-$\mathbb{Z}$ restriction `w451035`, and **Strassen asymptotic spectral functionals `v412880 P`** (`zero`, `mono`, `mul`, `push`, `add`, calibrated edge metric `d p q = g ![p, q]`).
   - `P/M82827.lean:13-52` specializes to `Flat` (`P = EuclideanSpace ℝ (Fin 2)` with `F.d p q = dist p q`), scaling-homogeneous functionals `w735106`, and the **$p$-adic tensor-power approximation predicate `Flat.w684939`** (approximating $T^{\otimes m}$ modulo $p^{b_p}$ for $p \in S$ by bounded-height tensors of spectral value $\le sm$ with $\prod_{p \in S} p^{b_p} \ge \|T^{\otimes m}\|_\infty e^{cm}$).
   - `P/M84683.lean:75-87` + `P/M19771.lean:13-14` + `P/M59042.lean:82-97` (`w303269.w549186`, calling `Liouville.w103917` in `P/M56687.lean:91-160` and `Flat.subst` / `w296995` in `P/M59938.lean` / `P/M20778.lean`) prove from `w026558` the existence of a **minimal spectral functional `F : Flat` (`w039973`) obeying the $p$-adic Liouville lower bound** $v - \kappa N \le \max(s, 0)$.

5. **Adelic Continuous-Geometry / CAT(0) Bruhat–Tits Building Space `A : v746865` (`P/M44547`, `P/M35644`, `P/M81685`, `P/M18843`, `P/M52314`, `P/M32461`, `P/M07851`):**
   - `P/M44547.lean:17-26` (`w569298`, `w211205`) builds `A : v746865` from `w039973`.
   - `P/M35644.lean:22-41` (`w058570 K`): normalized-dimension modular subspace lattice `M.Sub ι` over $K$ with $\mathbb{R}$-filtrations `w560912` (`P/M81685.lean:13-38`, $L^2$ metric `w823143`), isometric group action, free/additive convolution `⊞₂`, and independence.
   - `P/M32461.lean:26-67` (`v746865` extends `w058570 ℚ`): equips $A$ with (i) at every prime $\ell$, a discrete-valuation **CAT(0) space / Bruhat–Tits building** `pl ℓ : w877358 (M.Sub Unit)` (`P/M18843.lean:24-185`) featuring geodesic rays and **Busemann functions `b y n`** obeying the CAT(0) law of cosines `dist n (v.v885041 y)^2 ≤ dist n o^2 + ‖y‖^2 - 2 * v.b y n` (`P/M18843.lean:182-185`); (ii) at every prime $P$, a **characteristic-$P$ reduction** `res P : w058570 (AlgebraicClosure (ZMod P))` and dense `Core (res P)` (`P/M07851.lean:15-30`); and (iii) the **Arakelov product formula** `w626813` (`P/M32461.lean:46-54`): $\sum_{\ell} \log \ell \cdot \sum_i \mathrm{rel}_\ell \le \mathrm{archimedean}$.

### 2.2 Engine 1: `project-zeros` (`ERH`, `ArtinHolomorphy`, `DedekindConjecture`)

- **Trace from `ExtendedRiemannHypothesisProvedB.lean:10`:**
  `w920300.w591126.w012975` (`P/M80051.lean:11`) $\leftarrow$ `w551064` (`P/M05175.lean:72`) $\leftarrow$ `w930170.w012975` (`P/M33739.lean:66-129`), taking TWO hypotheses:
  1. `v648205.v879065.w797686 : w230043` (`P/M73338.lean:36`): entire completed zeta function $\xi_K(s)$ with functional equation `w981180 : ξ (1 - s) = ξ s` (`P/M33739.lean:68, 122`).
  2. `w883580.w578280 : w883580.w697485` (`P/M26845.lean:17` $\leftarrow$ `P/M13249.lean:34` `w442776`, `P/M87040.lean:11-17`): for every number field $K$, $(s - 1)\zeta_K(s)$ extends holomorphically and **nowhere-vanishingly** to $\mathrm{Re}(s) > 1/2$.
- **How `w883580.w697485` is proved from `v746865`:**
  - `P/M43707.lean:14-25` (`w217933`) + `P/M66326.lean:24-54` (`w991270`) base-changes `A : v746865` to any Galois $L/\mathbb{Q}$ (`w178017 L` in `P/M33057.lean:14-72`).
  - `P/M56340.lean:18-26` (`w621260`, using `w564037` in `P/M77734.lean` / `P/M70148.lean`) + `P/M62381.lean:21-179` (`w525077`) + `P/M98999.lean:12-130` (`w979540`) establish `w238839 (w761053 L) (w844987 L) δ` (`P/M29208.lean:27-39`) for **every** $\delta \in (0, 1/2)$: for all completely split primes $q \in \mathcal{Q}_L$ in $[x^A, x^B]$ and every Frobenius element $c \in \mathrm{Gal}(L/\mathbb{Q})$,
    $$\sum_{p \in S} \mathrm{sh}(c, p) \log p \left(\frac{W(x/p)}{x} - \frac{W(qx/p)}{qx}\right) \le \frac{4}{|G|} \log q + C x^{-\delta},$$
    where $W(y) = \int_0^y \frac{1 - (\max(1-u, 0))^4}{u}\,du$ (`P/M40988.lean:12-16`).
  - `P/M42408.lean:39-150` (`w409637`) sums this one-sided upper bound over all $c \in \mathrm{Gal}(L/\mathbb{Q})$ to obtain **two-sided exponential decay** $|S_c(t) - \ell| \ll e^{-(\delta/4)t}$ of the 3-point smoothed Chebyshev difference `w356871` (`![12, -24, 12]` at `![1, 2, 3]`).
  - `P/M85263.lean:28-150` (`w458222`) takes the **Laplace transform** of $S_c(t) - \ell$, analytically continuing $\sum_p \mathrm{sh}(c, p)\log p \cdot p^{-w} - \frac{1}{|G|(w-1)}$ to $\mathrm{Re}(w) > 1 - \delta$ for all $\delta < 1/2$.
  - `P/M18855.lean:18-135` (`w645951`) sums over $c \in \mathrm{Gal}(L/K')$ to continue $-\zeta'_{K'}/\zeta_{K'} - 1/(s-1)$ holomorphically to $\mathrm{Re}(s) > 1/2$, forcing $\zeta_{K'}(s) \neq 0$ for $\mathrm{Re}(s) > 1/2$ (`P/M58923.lean:12-21`). Functional-equation reflection (`P/M33739.lean:107-128`) closes `ERH`!
- **`ArtinHolomorphy` & `DedekindConjecture`:** `Statements/ArtinHolomorphyProved.lean:4` $\to$ `P/M13623.lean:13-14` $\to$ `P/M86128.lean:7-19` $\to$ `P/M20676.lean:26-88` (Brauer induction `hB` + Hecke $L$-functions + `ERH` `w697485` + pole-ruling filter `w314569 : w850815` in `P/M42831.lean:18-24` and `P/M92361.lean:17-20`). `DedekindConjecture` (`P/M72031.lean:6-10`) follows immediately from `ArtinHolomorphy`.

### 2.3 Engine 2: `project-11` (`EffectiveSubspace`, `EffectiveRoth`, `AbcInequalityRationals`, `ClassGroupsAndFields`)

- **Master Witt-Vector Vanishing Engine (`P/M51623.lean:32-33`, `P/M95433.lean:17-19`, `P/M54950.lean:17-19`, `P/M56484.lean:82-120`):**
  - `E.w969710.w323943` (`P/M98521.lean:65`) takes `A : v746865` with `d.w339979 2000` (`P/M54950.lean:17`), combines with `w873140.w457980` (`P/M02305.lean:28`, `P/M67108.lean:54-61`), and proves `w873140.w794403 : w564828.w877623 v285448 (w761092 w257939)`.
  - `v285448` (`P/M56484.lean:90-101`) and its number-field upgrade `w763284` (`P/M56484.lean:104-119`, using `σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))`) assert that for any height-bounded point $z$ obeying polynomial relations $\rho_i(z) = 0$ and coprime polynomial values $u_{j,f}(z)$ whose weighted log-sum exceeds $\gamma_j + 1/k$, there exists a good prime $p > k$ (not dividing $M$) at which **every polynomial in the $s$-step weighted Witt-vector vanishing ideal `null` vanishes at $z$**.
- **Downstream instantiations in `project-11`:**
  - `EffectiveRoth` (`P/M45653.lean`, `P/M00090.lean:98-143`): single call to `w794403` (`Fin 3`, `Fin 2`, `s = 2`) $\implies$ single-exponential threshold `rothExplicitThreshold`.
  - `EffectiveSubspace` (`P/M50883.lean`, `P/M21481.lean:40-150`): Schmidt's exterior-power reduction (`Finset.range n`, `n.choose k` at `P/M21481.lean:112`) feeding into `w794403` $\implies$ `singleBound` (single-exponential in $d, t$; zero towers!).
  - `AbcInequalityRationals` (`P/M51623.lean:25-35`, `P/M09223.lean:24-58`): applies `v285448` at iterated ramification depth `depth j = 2^(4j - j/11 - 2)` with `size j ≤ 2^(48j(depth j + 1))` $\implies$ $\log c \le \mathrm{tower}\ 2\ (Aj + C) \implies c \le \mathrm{tower}\ 3\ (12n + 90)$.
  - `ClassGroupsAndFields` (`P/M24334.lean`, `P/M43789.lean:18-46`, `P/M40022.lean:14-20`): calls `w873140.w794403` via an $i \ge 8$ height/number-field ABC engine (`w802878`, `w227055`, `w865362`) to derive `fiveExponentialsConstant` (`tower 5`) and `towerConst` (`tower 6`).

### 2.4 Engine 3: `project-03` (`ErdosSzemeredi`, `SkolemProblem`, `SkolemPositivity`)

- **`ErdosSzemeredi` (`Statements/ErdosSzemerediProved.lean` $\to$ `P/M05309.lean:18-26` $\to$ `P/M64160.lean`, `P/M90448.lean`, `P/M23267.lean`, `P/M11123.lean`):**
  - `P/M11123.lean:9-10` calls `w439130.V.w121505.w293031.1` (the **Effective Vojta** engine!) to prove `w090993 : w526484 (fun g => tower 5 (10^8 (g+1)^3))`.
  - `P/M90448.lean:32-109` (`w903589`) proves `v502187` (`P/M64160.lean:74-80`): for $S$-units $u_1, \dots, u_k \in K^\times \setminus \{1\}$ satisfying no low-degree algebraic relation `¬ w536890 (G g)`,
    $$\frac{1}{[K:\mathbb{Q}]}\sum_{q \in S}\sum_{j=1}^k \max(0, v_q(u_j - 1))\log Nq \;\le\; \sum_{q \in S}\log Nq + (4r^2+1)T + \varepsilon\sum_j h(u_j) + (2r^2 + 2k + G(g)).$$
  - `P/M23267.lean:288-340` (`w851440`) combines `v502187` with Northcott height counting (`w077733`) and Schwartz–Zippel relation avoidance (`w838012`) to refute the valuation-congruence explosion `v581810` forced by `left : v141759` (`P/M64160.lean:14-61`, entropy/BSG valuation clustering when both $|A+B|$ and $|AC|$ are small).
  - `v152670` (`P/M64160.lean:89-97`) telescopes `ThreeSets` to `ManyTerms` ($h$-fold) inside `tower 9`.
- **`SkolemProblem` & `SkolemPositivity` (`Statements/SkolemProblemProved.lean` $\to$ `P/M59839.lean`, `P/M21545.lean`, `P/M85133.lean`; `SkolemPositivityProved.lean`):**
  - Directly invokes `EffectiveSubspace` (`w439130.v447140.v804606`, `P/M21545.lean`) on the exponential-polynomial representation $\sum P_i(k)\alpha_i^k = 0$ after passing to the `skolemPeriod N = ((2 N!)^(N! + 1))!` arithmetic progressions.

### 2.5 Engine 4: `project-10` (`SzpiroConjectureSharp`), `project-zilber-pink` (`ZilberPink`), & `project-06` (`VojtaConjecture`)

- **`SzpiroConjectureSharp.OverRationals` (`project-10/src/P/M04824.lean:15-26`):** Directly invokes `AbcInequalityRationals` at `n + 5` (`tower 3 (12(n+5)+90)`) on $c_4^3 - c_6^2 = 1728\Delta$ with Ogg–Shafarevich Kodaira-symbol conductor (`oggValues`), proving $\max(|c_4|^3, c_6^2, 1728|\Delta|) \le B^{12}$, $h_F(W) \le \log B$, and $\mathrm{Tam}(W) \le (2k)^{2^k} B^{12/k}$ where $B = 6(K(36N)^{1+\varepsilon})^{1/(2(1-5\varepsilon))}$.
- **`ZilberPinkConjecture` & `ZilberPinkHeights` (`project-zilber-pink/src/P/M06008.lean`, `P/M06673.lean:5-8`, `P/M85766.lean:10`, `P/M87109.lean:8-13`, `P/M45190.lean:60-80`):** Imports `w883580.w578280` (**`ERH`** from `P/M26845.lean`) directly into `v648205.w830868`, deduces effective Lagarias–Odlyzko Chebotarev (`w670450 = li(x)`), and feeds both into `w175273.w948981.w762344` (Pila–Zannier / o-minimal point counting + large Galois orbits).
- **`VojtaConjecture` (`project-06/src/P/M11458.lean:257-317`):** Combines an atlas / dualizing-sheaf / jet construction (`w662444`) with the Witt-vector master theorem `w439130.V.w121505` (`w544595`, outer `tower 3`).

---

## 3. Verbatim Key Theorem Statements (Transcribed from `/tmp/alpoge_shop/statements/statements_only/`)

### 3.1 `ExtendedRiemannHypothesis.lean` (Zero Towers)
```lean
def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)
```

### 3.2 `EffectiveRoth.lean` (Single-Exponential, Zero Towers)
```lean
def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

def rpow_lt_abs_sub_of_rothExplicitThreshold : Prop := ∀ (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : rothExplicitThreshold f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y),
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|
```

### 3.3 `EffectiveSubspace.lean` (Single-Exponential in $d, t$, Zero Towers)
```lean
def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

def exists_hyperplane_of_singleBound : Prop := ∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x))
    (hlt : singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x),
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)
```

### 3.4 `AbcInequalityRationals.lean` (`tower 3`)
```lean
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)
```

### 3.5 `ClassGroupsAndFields.lean` (`tower 5` / `tower 6`)
```lean
def fiveExponentialsConstant (d g : ℕ) : ℕ := tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)
def towerConst (g : ℕ) : ℕ := AbcStatement.tower 6 ((g + 2) ^ 27)
```

### 3.6 `ErdosSzemeredi.lean` (`tower 9`, Characteristic 0 Number Fields Only)
```lean
def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)
def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)
```

### 3.7 `SkolemProblem.lean` & `SkolemPositivity.lean` (`tower 6` / `tower 7`)
- `SkolemDecidable : ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0` with explicit bound `skolemExplicit N M` (`2 ^ 2 ^ tower 4 (2N + N! + 440)` = `tower 6`) and `SkolemZeroSet` computing the exact finite set plus periodic arithmetic progressions of all zeros for **arbitrary** order $N$.
- `positivityDecision` for all **simple** (`Separable`) recurrences with `signsExplicit k H = tower 7 (k! + H + 490)`, plus `PositivityOrderFive` and `PositivityTame` (`dominantCount ≤ 5`, `= 7`, or `= 6 ∧ ¬IsCriticalClass 7`).

---

## 4. Rigorous Complexity-Theory & `bitcoinmath` Derivations (Probe 2)

### 4.1 Zero-Tower Tier (`ERH`): Track 65 `CNOT`/`PLU` Sharpness & Honest PNT Caveat

In Track 65 (`rhofloor/sketches/frontier_tracks/track65_leapB4_hub_smachine_proofdag_and_3sweep_cnot/PROOF_DRAFT.md:89-99`, `verify_track65.py:379-397`), for a prime $p \in [2^b, 2^{b+1})$ with $b \ge 127$, the Paley Legendre–Hankel $p \times p$ matrix achieves $r R(r) \ge \frac{1}{896} p^2 b^2 - O(p b k) \ge \frac{1}{1024} p^2 b^2$ across $K = \lfloor b/3 \rfloor - \lfloor b/16 \rfloor - 2$ dyadic scales, giving $a = 1/32$ and $g_1 + g_2 > a K b p - 2p > p b^2 / 150$.

For arbitrary $N \in [2^B, 2^{B+1})$ (including $N = 2^B$), Track 65 places a prime-sized $p \times p$ corner inside $N \times N$ and completes the diagonal greedily:
- **Track 65 Bertrand (`N/2 < p ≤ N`):** Because $p^2 \ge N^2 / 4$, the effective rigidity constant drops by $1/4$ to $c_0 = 1/4096 = (1/64)^2$, so $a = 1/64$ and $b = B - 1$, giving $\max_{B \in [128, 512]} \frac{B^2}{(1/64) K b - 2} = 268.4032 < 400$ (proved **`N B² / 400`**, asymptotic limit $\frac{13}{3072} \approx \frac{1}{236.31}$).
- **Under Unconditional `ERH` (Schoenfeld 1976 / Carneiro–Milinovich–Soundararajan 2019):** There is a prime $p \in (N - \Delta, N]$ with $\Delta \le \frac{1}{4\pi}\sqrt{N}\ln^2 N$ (and $\Delta \le \frac{22}{25}\sqrt{N}\ln N$ by CMS). At $B \ge 128$, $1 - p/N \le 3.40 \times 10^{-17}$, so $(p/N)^2 > 1 - 2^{-50} \gg 896/1024 = 7/8$. Thus **`a = 1/32` survives with zero loss**, yielding:
  $$\max_{B \in [128, 512]} \frac{B^2}{\frac{1}{32} K b - 2} \;=\; \frac{1849}{14} \;\approx\; 132.0714 \quad (\text{achieved at } B = 129, b = 128, K = 33).$$
  Hence **`N B² / 150`** (and sharply **`N B² / 133`**, or **`N B² / 124`** using the `1/900 < 1/896` slack `a = 1/30`; asymptotic $\frac{13}{1536} \approx \frac{1}{118.15}$) replaces `N B² / 400` — a **`2.67×`–`3.22×` constant sharpening**!
- **Crucial Honesty Caveat:** Explicit **unconditional** PNT (Dusart 2018: prime in $(N(1 - \frac{1}{25\ln^2 N}), N]$ for $N \ge 3{,}967{,}380$) ALREADY gives $1 - p/N \le 5.08 \times 10^{-6}$ at $B = 128$, so $(p/N)^2 > 0.999989 \gg 7/8$, which ALREADY recovers `a = 1/32` and `N B² / 133` without ERH! And neither ERH nor PNT gives a $\mathrm{poly}(B)$-time deterministic search for $p \le 2^B$ (that requires Cramér's $O(\log^2 N)$ gap, not ERH's $O(\sqrt{N}\log N)$).

### 4.2 Zero-Tower Tier (`ERH`): Deterministic Algorithms, `BPP = P`, and `NIST P-521` Fortress

- **Deterministic algorithms unlocked unconditionally by `project-zeros`:**
  1. Miller (1976) / Bach (1990) primality testing in deterministic $\tilde{O}(\log^4 n)$ using witness bound $2(\ln n)^2$ (`secp256k1` $\le 62{,}973$; `NIST P-521` $\le 260{,}829$).
  2. Ankeny (1952) / Bach (1990) least quadratic non-residue $\le 2(\ln p)^2$ $\implies$ deterministic poly-time square roots mod $p$ (Tonelli–Shanks).
  3. Polynomial factoring over $\mathbb{F}_p[x]$: Rónyai (1988) gives deterministic $\mathrm{poly}(\log p)$ for fixed degree $d$, and Evdokimov (1994) gives deterministic **quasi-polynomial** $(d^{\log d}\log p)^{O(1)}$. Full deterministic $\mathrm{poly}(d, \log p)$ factoring remains **OPEN even under ERH**.
  4. **Why ERH does NOT imply `BPP = P`, general `PIT ∈ P`, or any super-linear Boolean circuit lower bound:** By Impagliazzo–Wigderson (1997), `BPP = P` follows from $\mathsf{E} \not\subset \mathrm{SIZE}(2^{\varepsilon n})$; by Kabanets–Impagliazzo (2004), deterministic `PIT` implies `NEXP ⊄ P/poly` or `PERM ∉ VP`. ERH asserts square-root cancellation of Dedekind/Dirichlet character sums $\sum \chi(p)$ — giving hitting sets for *multiplicative / character probes*, NOT general Boolean or arithmetic circuits.
- **`NIST P-521` Fortress Bridge (`rhofloor/RhoFloor/XedniLiftingAndERHRigidity.lean`):**
  - `XedniLiftingAndERHRigidity.lean:860-887` already proves unconditionally (via kernel-checked 8-step ECPP `p521_cm_q277_prime`) that `NIST P-521` has exact Frobenius conductor $f = 1$ and 523-bit fundamental CM discriminant $|D_{521}| > 2^{522}$, and that `ExplicitERHClassNumberLB 13 hClass` implies **`h(-D_{521}) > 2^254`** (`probe_alien6c.py` verifies exact $\log_2(\sqrt{|D_{521}|} / (13\ln\ln|D_{521}|)) = 255.2291 > 254$).
  - **Exact formal gap to `project-zeros`:** Since $\zeta_{\mathbb{Q}(\sqrt{-D})}(s) = \zeta(s) L(s, \chi_{-D})$, `ExtendedRiemannHypothesis.Statement` immediately gives GRH for all quadratic Dirichlet $L$-functions with **zero towers**. Bridging to `ExplicitERHClassNumberLB 13 hClass` requires formalizing ONLY two classical zero-tower theorems: (i) Dirichlet's Class Number Formula $h(-D) = \frac{\sqrt{D}}{\pi} L(1, \chi_{-D})$ ($D > 4$ fundamental), and (ii) the explicit Littlewood–Bach / Lamzouri–Li–Soundararajan (2015) lower bound $L(1, \chi_{-D}) \ge \frac{1 + o(1)}{2e^\gamma \ln\ln D}$ ($2\pi e^\gamma \approx 11.1908 < 13$).
  - **Contrast with `AbcInequalityRationals` (`tower 3`) on `p521_xedni_abc_conductor_explosion`:** The smallest valid index with $\varepsilon = \frac{1}{n+1} < \frac{1}{5}$ is $n = 5$ ($\varepsilon = 1/6$), where $K = \mathrm{tower}\ 3\ (150) = 2^{2^{2^{150}}}$, so $\log_2 \log_2 K = 2^{150} \approx 1.427 \times 10^{45} \gg 1044$. Thus $2^{1044} < K^{36}\operatorname{rad}(\cdot)^{42}$ holds vacuously even for $\operatorname{rad} = 1$!

### 4.3 Single-Exponential & Tower-of-2s Tiers (`EffectiveSubspace`, `Skolem`, `ErdosSzemeredi`)

- **Depth-3 `ΣΠΣ`, Sparse `PIT`, `roABP`, & Waring Rank:**
  - General bounded top-fanin `ΣΠΣ(k)` `PIT` already has unconditional rank bounds $O(k^2 \log d)$ (Saxena–Seshadhri 2012) and $O(k^2)$ over $\mathbb{C}$ (Dvir–Saraf–Wigderson 2014). What `EffectiveSubspace` uniquely unlocks is **effective height bounds on non-degenerate vanishing sums of $S$-units** ($\sum_{i=1}^r x_i = 0$, $x_i \in \mathcal{O}_{K,S}^\times$) and **lacunary / exponential-polynomial identities** — directly powering `SkolemProblem` decidability (`tower 6`) for 1-letter `roABP` / linear-orbit hyperplane hitting ($\exists k,\, v^T M^k w = 0$), which settles **computability** (`Decidable`), NOT polynomial-time complexity (`P` vs `PSPACE`) or general `VP ≠ VNP` / Waring rank over $\mathbb{Q}/\mathbb{C}$.
- **`ErdosSzemeredi` (`tower 9`) Characteristic-0 Lock:**
  - Proved strictly for `[NumberField F]` via Vojta (`v502187`) + Northcott (`w077733`) + discrete valuations.
  - **Cannot transfer to $\mathbb{F}_p$:** In $\mathbb{F}_p$, $A = \mathbb{F}_p^\times$ has $|2A| = p$ and $|A^{(2)}| = p - 1$; even for $|A| = \lfloor p^{1/2}\rfloor$ (`probe_alien6c.py`: $p = 101, |A| = 10, h = 3$), $\max(|3A|, |A^{(3)}|) \le 101 \ll 10^{2.9} = 794.3$. Over $\mathbb{F}_{p^2}$, the subfield $A = \mathbb{F}_p$ has $|hA| = |A^{(h)}| = |A|$ for every $h \ge 2$. Thus $\mathbb{F}_p$ multi-source / affine extractors are **unaffected**, while **char-0 rational ring extractors** and **bounded-alternation `+`/`×` expansion over $\mathbb{Q}$** gain sharp asymptotic exponent $h - \varepsilon$ as $|A| \to \infty$ (with zero finite-size usability due to `tower 9`).

---

## 5. Probe 3 Proofs & Complete Rule #0 Autopsy

### Theorem 5.1 (Generalized Alpöge–Claude Odd-Determinant Mod-$\mathbb{Z}$ Rank Lower Bound)
*Stolen directly from `project-zeros/src/P/M48715.lean` (`w142693`, `w056803`).* Let $B \in \{0, 1\}^{M \times M}$ be any binary matrix with $k = \operatorname{rank}_{\mathbb{F}_2}(B) \ge 1$. Suppose $A \in \mathbb{Q}^{M \times M}$ satisfies $|A_{xy}| \le 2^h$ and $\exists Z \in \mathbb{Z}^{M \times M}$ with $|\frac{1}{2} B_{xy} - A_{xy} - Z_{xy}| \le \frac{1}{16 k}$ for all $x, y$. Then:
$$\operatorname{rank}_{\mathbb{Q}}(A) \;\ge\; \frac{2 k}{h + \lfloor \log_2 k \rfloor + 5}.$$

*Proof.* Restrict to a $k \times k$ submatrix $B_S$ with $\det(B_S) \equiv 1 \pmod 2$. Writing $E_S = \frac{1}{2} B_S - A_S - Z_S$, we have $A_S + E_S = \frac{1}{2}(B_S - 2 Z_S)$ and $\det(B_S - 2 Z_S) \equiv \det(B_S) \equiv 1 \pmod 2$, so $|\det(A_S + E_S)| \ge 2^{-k}$. Expanding $\det(A_S + E_S)$ over column choices with at most $r = \operatorname{rank}_{\mathbb{Q}}(A_S) \le \operatorname{rank}_{\mathbb{Q}}(A)$ columns from $A_S$ gives $2^{-k} \le 2^k k!\,\varepsilon^k(2^h/\varepsilon)^r \le 8^{-k}(2^h \cdot 16 k)^r \implies 4^k \le 2^{(h + \lfloor\log_2 k\rfloor + 5)r}$, yielding the claim. *(Verified on 30/30 random integer matrices $Z$ for $k = 4, 6, 8$ via exact Bareiss determinant in `probe_alien6c.py` Section 3A.)* $\blacksquare$

### Theorem 5.2 (The Planarity Chasm for `P/M32970.lean: w747749`)
For every $N \ge 1$, the Alpöge–Claude crossing tensor `w747749 N` on $n = 4N$ Boolean variables $(x_0, x_1, x_2, x_3) \in (\{0,1\}^N)^4$ satisfies:
1. **Planar 4-Cycle Obstruction:** Across the 4-mode partition $(V_0, V_1, V_2, V_3)$, $\operatorname{rank}_{\mathbb{F}_2}(01|23) = \operatorname{rank}_{\mathbb{F}_2}(03|12) = 2^{2N}$ while $\operatorname{rank}_{\mathbb{F}_2}(02|13) = 1$, giving maximal planar crossing gap $\chi_{\mathrm{cross}} = +2N$.
2. **Trivial Unrestricted Circuit Complexity:** `w747749 N` is computed identically by a depth-2 `AC⁰[⊕]` circuit with **exact Multiplicative Complexity $\mathrm{MC}(\mathrm{w747749}_N) = 2N - 1$** (linear in $n = 4N$):
   $$\mathrm{w747749}_N(x) \;=\; \bigwedge_{b=0}^{N-1} \bigl((1 \oplus x_{0,b} \oplus x_{2,b}) \land (1 \oplus x_{1,b} \oplus x_{3,b})\bigr).$$
*(Verified exhaustively on all $2^{4N}$ inputs for $N = 1, 2, 3$ — `0/16`, `0/256`, `0/4096` errors — in `probe_alien6c.py` Section 3B.)* $\blacksquare$

### Theorem 5.3 (Rule #0 + Naturalness + Algebraic Kill of the Extracted Invariants)
Translating `w056803` (`AlpModZ-Shift` on $D_f(x,y) = f(x\oplus y)\oplus f(x)\oplus f(y)\oplus f(0)$) and `w747749` (`AlpCross-4Mode` $\chi_{\mathrm{cross}}$) into general-circuit invariants fails all three pillars of Rule #0 (`probe_alien6c.py` Section 4):
1. **Over-firing on `MC4_KILLER_6` (`n = 6`, 4 AND gates):** `MC4_KILLER_6` scores `rkD = 30` (`w056803` LB `= 6.00`), strictly beating `MAJ_5` (`14`, `3.11`), `PERM3/DET3_m2` (`18`, `3.60`), and `ALPOGE_CROSS_8` (`14`, `3.11`). On `AlpCross-4Mode`, `MC4_KILLER_6` scores **`+0.904`** (and 50 random `MC <= 4` DAGs reach **`+2.000`**), strictly beating `CLIQUE3_5V` (`+0.874`), `PHP_4_3` (`+0.883`), `PERM3/DET3_m2` (`+0.263`), `MAJ_5` (`0.000`), and **`GF_INV_7` (`0.000`)**.
2. **Razborov–Rudich Naturalness Collapse:** `RAND_6_ODD` hits 100% saturation (`rkH = 64`, `rkD = 62`, `w056803 = 11.27`), and `RAND_7_ODD` hits `rkH = 128`, `rkD = 126`, `w056803 = 21.00`, nearly **doubling** `GF_INV_7` (`62`, `11.27`). Why? Because over $\mathbb{F}_2$, $\operatorname{rank}_{\mathbb{F}_2}(H_f)$ is bounded above by the downward-closed ANF monomial shadow $|\{A : \exists S \supseteq A,\, \hat{f}_S = 1\}|$, which saturates to $2^n$ for any odd-weight function (including `AND_n` at `MC = n - 1` and 50% of random truth tables!).
3. **Algebraic `PERM_3` vs `DET_3` Blindness:** Over $\mathbb{F}_2$, `PERM_3 == DET_3` identically. Over $\mathbb{Q}$, across **all $\binom{9}{4} = 126$ balanced `4|5` cuts**, $\operatorname{rank}_{\mathbb{Q}}(\mathrm{PERM}_3) = \operatorname{rank}_{\mathbb{Q}}(\mathrm{DET}_3) \in \{5, 6\}$ (`0/126` separations!). And while the $\mathbb{Q}$-shift Walsh–Hadamard sparsity separates integer `PERM_3` (`34/512`) from `DET_3` (`24/512`) via antisymmetry cancellation, it explodes to `512/512` on `mod 2` and `50/64` on `MC4_KILLER_6` (`64/64` on `RAND_6_ODD`), confirming zero structural circuit-lower-bound power.

---

## 6. Bottom-Line Conclusion

The Alpöge–Anonymous–Claude corpus is a monumental achievement in **arithmetic geometry powered by a planar tensor-network / diagonalization / Strassen-spectrum bootstrap** — and the fact that **all 15 projects trace to `P/M32970.lean` (`w747749` + `w056803`)** is a genuine proof-architecture revelation. Yet precisely because its root hardness target `w747749 N` has linear general-DAG complexity `MC = 2N - 1`, and because every higher layer (`Flat`, `Liouville`, CAT(0) Bruhat–Tits `v746865`, `WittVector p`) is anchored to characteristic-0 primes and archimedean-vs-$p$-adic product formulas, **the engine does NOT transfer to `P ≠ NP` or `VP ≠ VNP`**. Its sole immediate, zero-tower, high-value payoff for `bitcoinmath` is discharging the Littlewood–Bach ERH hypothesis `ExplicitERHClassNumberLB 13 hClass` for `NIST P-521` ($h(-D_{521}) > 2^{254}$) in `XedniLiftingAndERHRigidity.lean`.
