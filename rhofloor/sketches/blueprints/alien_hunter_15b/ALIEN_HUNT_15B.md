# Alien Hunter 15B · What survives the verifier

Paul, **the degree obstruction can be removed. The worst-case linear-helper problem remains open in this investigation.** The strongest quantitative change to the proposed Williams calculation is a sufficient **two-copy** counting budget. For a $3N$ target that is $6N$ products. We do not have the general solver at that budget.

[Proofs and external dependencies](STRUCTURED_TSEITIN_PROOFS_15B.md) · [Deterministic finite checks](probe_alien15b.py) · [Track 74 scope](../../frontier_tracks/track74_alien6b_williams_mc_capp_avoid_forcing/PROOF_DRAFT.md)

## 1 · Full degree

One concrete class on $n$ inputs uses up to $\lfloor n/100\rfloor$ shared dense quadratic bits. A score adds polynomially bounded integer weights on bits, each a local two-variable function XOR a parity of the shared bits. A polynomial-size Boolean circuit can inspect the dense bits and a constant number of scores. This includes AND, majority, MOD₃ and weighted cut scores on **all** pairs. Three signed projections of one witness followed by any fixed predicate admit deterministic exact counting in $2^{0.995785n+o(n)}$ time or better. Adding a constant number of arbitrary dense quadratic systems as predicate inputs retains inverse-polynomial additive CAPP. The paired or direct three-answer transfer in 3B yields an $\mathrm E^{\mathrm{NP}}$ exclusion for this hybrid, using the cited hierarchy and PCP theorems. The shared-list condition concerns score terms only.

| Test | Deterministic guarantee | Scope after verification |
|---|---|---|
| ANY of $M$ arbitrary quadratics | $O^*(2^M)$ exact | Full expansion requires $qM<n$ for strict exponent gain. The constant-ratio suprema at $q=1,2,3$ are $1,1/2,1/3$. Only $q=1$ overlaps $2M\ge n$. |
| AND of polynomially many arbitrary quadratics | Polynomial additive CAPP by [Williams's small-bias method](https://people.csail.mit.edu/rrw/counting-sosa.pdf) | Arbitrary Boolean combination of three projected answers costs at most seven nonempty joins and error $13\eta$ for per-join error $\eta$. |
| Local scores and $b$ dense bits | $O^*(2^{n-\lfloor k/2\rfloor+2b})$ exact for $k$ jointly independent input positions | Literal scores keep $k=n$ under projections. |
| All pair scores and $b$ dense bits | $O^*(7^{\lceil n/3\rceil}2^{2b})$ exact | Three copies cost at most $6b$ added exponent bits. |
| MOD₃ of $M$ **unrestricted** quadratics | $2^{(1-2^{-84})M}\operatorname{poly}(n,M,1/\eta)$ additive CAPP | Works at $M=n$ singly or $M=\lceil n/2\rceil$ per copy in the pair transfer. No practical crossover claimed. |
| Polynomial-size fixed-depth AC⁰ or ACC over quadratics | [Williams's exact ACC bound](https://arxiv.org/pdf/1401.2444) gives $2^{n-n^\epsilon}$ for some $\epsilon>0$. | Enlarge to ACC for the outer predicate. This bound gives no constant exponent saving. |
| Unrestricted polynomial-width SYM or THR over arbitrary quadratics | No general fixed saving obtained | The MOD₄ example in 1E rules out a uniform sparse Walsh approximation strategy for all symmetric tops. |

**Why MOD₃ improves on full enumeration.** A block of 75 bits has 75 singleton Walsh coefficients of the same phase and magnitude. A small multiple of signed majority cancels all 75. The correction has sup norm below one quarter of the deleted fraction. Truncating the number of corrected blocks gives exponentially small error while excluding most frequency masks asymptotically. The $2^{-84}$ saving follows from explicit binomial bounds. The proof is independent of the finite toy calculation. A variable residue on $\lceil n/2\rceil$ pair products attains degree $n$ at every length.

**Natural proofs.** Having degree-$n$ members only defeats the elementary maximum-degree argument. For polynomial AC⁰ over quadratics, 1D gives a polynomial-time truth-table rank property of density at least one half that separates majority. No classification of every lower-bound proof for the hybrid follows.

### Finite checks

| Example | Measured result |
|---|---|
| 10 inputs, six arbitrary dense quadratics | AND, MAJ, MOD₃ accepted 21, 684 and 360 inputs respectively, using 64, 64 and 32 nonzero Walsh terms. |
| Three projections of AND on 102 bits, keeping disjoint blocks of 34 | Exact probability $2^{-102}$. CAPP on 65,536 masks gave $13229409397824511/1152921504606846976$. The bound is additive $50/256$. |
| OR of three projected copies of the same 12-bit AND XOR quadratic | $3577/4096$, hence degree **12**. |
| 20-bit AND XOR dense quadratic | $524799/1048576$, degree **20**, four split sign sums. |
| Nine inputs, all 36 pairs and two dense masks | Packed matrix count $198/512$. Joining three more MQ equations gave exact $25/512$ and CAPP $6605/131072$. |
| MOD₃ truncation | $\binom{74}{37}=1746130564335626209832$ passes the squared bound. Toy $k=3,B=3,t=1$ has 350 supported masks out of 512. All coefficients agree with a second computation. |

The small score examples exercise the general algorithms at the stated $b$. They do not enforce the asymptotic $n/100$ subclass at those lengths. Work counts are not wall-clock speedup factors. The 102-bit example uses the product formula for disjoint pairs, with selected masks also checked by general elimination.

## 2 · Beyond $h=n$

Here $\operatorname{lin}$ is the minimum rank of a fixed **input** parity cut making every helper affine on every coset. A supplied rank-$k$ cut gives $2^k$ quadratic calls with $O(n^3+sn)$ work per coset for $s=O(n)$. Finding the minimum can be expensive. For these ten-bit examples a separate exhaustive direction-space search found the exact minimum. The left splitter chooses the first irreducible helper's left factor after simplifying dependent inputs. Each family has a single terminal and $h=s-1$. Each entry is **lin / static leaves / left leaves / accepting inputs** out of 1,024.

| Family | $s=15,h=14$ | $s=20,h=19$ | $s=30,h=29$ |
|---|---:|---:|---:|
| Layered rectangle | 2 / 4 / 128 / 128 | 3 / 8 / 128 / 192 | 3 / 8 / 128 / 224 |
| Shared product wires | 4 / 16 / 161 / 128 | 4 / 16 / 321 / 112 | 4 / 16 / 385 / 112 |
| Two local path blocks | 4 / 16 / 16 / 256 | 7 / 128 / 128 / 240 | 8 / 256 / 256 / 240 |
| Iterated bilinear chain | 9 / 512 / 49 / 253 | 9 / 512 / 166 / 267 | 9 / 512 / 173 / 127 |
| Seeded dense DAG | 9 / 512 / 482 / 263 | 9 / 512 / 509 / 265 | 9 / 512 / 512 / 258 |

All 15 counts agree with enumeration. On the local examples a separate block dynamic program also agrees. The chain exposes why static cuts and adaptive leaf counts are different. These are fixed examples, without an average-case inference.

| Resource | Sufficient regime | Exact limit of the argument |
|---|---|---|
| Helper count | $h\le(1-\delta)n$ by gate-order splitting | The resulting degree is at most $h+2$. |
| Certified static cut | $k\le(1-\delta)n$ even for $h=3n$ | Degree at most $k+2$. Two cuts may cost $2k$ jointly. |
| Supplied primal tree/path decomposition | $w+1\le(1-\delta)n$ | Charge XOR constraints too. Separate small widths need compatible orders. |
| Fixed multiplicative depth | Inverse-polynomial CAPP by Track 74 | Degree at most $2^d$. |
| Linear products, polylogarithmic factor supports | $2^{o(n)}$ exact via the [2026 sparse-equation preprint](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L1534-L1543) | Dense free parity masks can violate the sparsity hypothesis. |
| Generic MQ solver billed on $n+h$ variables | $h/n<247/1753,49/201,3057/6943$ at the three modeled rates | The rates concern randomized solving. Rescaling enlarged-space CAPP amplifies error by $2^h$. |

**A rigorous restriction on linearizing the whole transcript.** With independent uniform input masks per factor and fixed predecessor masks, a union bound over *all* affine flats forces at least $2^{n-O(\sqrt n)}$ affine leaves at $h=n$ and $2^{n-O_\epsilon(1)}$ for $h\ge(1+\epsilon)n$, except with exponentially small probability. This corrects the inference from the old fixed-plane $3/8$ heuristic. It leaves room for methods that avoid recovering every helper. Directed feedback vertex number is zero for every DAG. There is no hardness phase boundary proved from these parameters.

**Encoding costs.** Separate $k$-clauses and an AND tree use $(s,h)=(km-1,km-2)$, optimal for disjoint clauses when $n\ge km$. Repeated clauses can need just $(k-1,k-2)$. At $m=427,n=100$ the separate triple construction costs $(1280,1279)$, versus $(854,427)$ for a parity check that can accept a false formula. Disjoint clauses realize every violation pattern and force rank $m$ for exact linear sketches. Graphs of arbitrary quadratic maps force $\Omega(n^{3/2})$ helpers for some same-input MQ predicates, even with unrestricted terminals. No finite universal linear constant works for this representation. No optimal density-$4.27$ encoding or decision-reduction constant follows. The [2026 fixed-width counting result](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026), taken as stated, would already refute classical ETH and SETH.

## 3 · The verifier budget

The [Ben-Sasson–Viola PCP](https://www.ccs.neu.edu/home/viola/papers/AC0PCP.pdf) has polynomially many projected queries and a 3-CNF decoder. For each clause let $u,v,w$ be false bits. Guess an additional proof component $z$ and charge
$$
uv-2uz-2vz+3z+zw.
$$
This dominates $uvw$ and equals it at $z=uv$. Expanding products by XOR gives eight single or pair means per clause. For $L$ clauses, per-mean error $1/(48L)$ suffices. The canonical proof and these extra components form one $\mathrm E^{\mathrm{NP}}$ language with address length $N=m+O(\log m)$. This avoids a guessed routing constant. The polynomial number of calls and witness guess fit the hierarchy clock under the algorithm hypothesis of 3B.

| MC target at length $N$ | Sufficient pair XOR counting or inverse-polynomial CAPP | Direct three-copy violation |
|---|---:|---:|
| $s_N=\lfloor cN\rfloor$ | $2s_N$ products | $3s_N+2$ products |
| $3N$ | $6N$ | $9N+2$ |
| $\lfloor(1+\epsilon)N\rfloor$ | $\le 2(1+\epsilon)N$ | $\le3(1+\epsilon)N+2$ |

These are sufficient budgets of explicit constructions. No global optimality follows. A signed sum of counts cannot be evaluated with bare SAT bits. The general MC solver is missing. For context, a [December 2026 preprint](https://arxiv.org/abs/2612.22834) separately reports an explicit $1.5n-O(\log n)$ lower bound in P, covering fixed $0<\epsilon<1/2$ independently. The NEXP easy-witness route can inflate the arity polynomially. The NP and NQP theorems of [Murray–Williams](https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf) impose larger analysis-size hypotheses. Neither upgrade follows automatically for linear budgets.

## Three finite formalization targets

The estimates below concern new finite lemmas, assuming existing finite-sum and Track 74 infrastructure. They exclude complexity classes and external asymptotic theorems.

1. **Pair penalty and summed soundness**, 110–170 lines over bits and $\mathbb Q$. Exhaust the 16 inputs, prove the XOR identity, sum over clauses, average over seeds and bound the perturbation by $6L\eta$. This is the most direct correction to the old verifier budget.
2. **Common affine directions**, 140–230 lines over `ZMod 2`. For a vector-valued helper map prove that all cosets are affine iff all mixed differences vanish on the direction subspace. Extend from a basis using translation identities, then reuse the terminal counting certificate.
3. **MOD₃ truncation arithmetic**, 130–230 lines over `Nat` and $\mathbb Q$. Certify the squared central-binomial inequality and the weighted binomial tail bound $4^{t+1}\sum_{j>t}\binom Bj h^j(1+h)^{B-j}\le(1+5h)^B$. This isolates a finite part of 1E without complex phases, logarithms or asymptotic notation.

## Reproduce

From this directory run

```sh
nice -n 10 taskset -c 5 python3 -W error -B probe_alien15b.py
```

The reference run took about 4.4 seconds and reported 0 unused top-level definitions out of 41. Only standard-library modules are used. No Lean work or remote publication was performed.
