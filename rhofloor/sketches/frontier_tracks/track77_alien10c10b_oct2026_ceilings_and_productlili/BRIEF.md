# Track 77 · Tensor ceilings and the all-to-all shift reduction

[Lean entry point](../../../RhoFloor/Frontier/Track77.lean) · [Proof guide](PROOF_DRAFT.md) · [Verification record](TRACK77_LEAN_STATUS.md)

The two results concern different questions. The tensor calculation bounds the exponent obtained from a fixed scalar seed and a specified cover growth law. The circuit reduction needs a coding-to-flow comparison only for uniform product demand. Neither result settles that comparison.

## Fixed seeds

Write $C=\sum_e c_e$, $W=\sum_i w_i$ and $\gamma=RWb/C$. This is the ratio certified by the distance and capacity accounting. An upper bound on this expression need not bound the true optimum coding-to-routing ratio. All logarithms are natural.

* **Binary products.** On a finite loopless capacitated multigraph with distinct endpoints within each demand, assume every singleton satisfies the cut bound at rate $R$. Then $RW\le C$, so $\gamma\le b$ for $C,b>0$. With $RW>0$ and $b>1$, $c_{\rm bin}=\log\gamma/(2\log b)\le 1/2<1$. Doubling the log-log size denominator halves the exponent, giving at most $1/4$. For the limit, both $b_j$ and $\gamma_j$ square at every step and $|\log\log n_{j+1}-\log\log n_j-2\log b_j|\le K$ for a fixed $K$. A sufficient condition is $\log n_{j+1}/(b_j^2\log n_j)\in[e^{-K},e^K]$, with $n_j>1$ and $b_j>0$.
* **Addition chains.** The heavy-parent spine omits the seed. Its sum $S$ satisfies $S+2\ge 2E$ at exponent $E$, with equality exactly when every visited split has equal exponents. For a repeated block with $E>1$ the limiting factor is $S/(E-1)$. Doubling gives 2, tripling gives $5/2$, Fibonacci gives $\varphi+1$, and repeated addition of one diverges. Uniqueness concerns the finite optimum and repeated blocks. A finite irregular prefix need not change an infinite chain's limiting factor.
* **Proximity.** An edge-preserving inner copy carrying sources to distinct sources preserves a pair within $\delta$. An aligned incidence cycle of length $2s$ with each physical transition costing at most $\delta$ can protect distance $b^2$ only if $2s\delta\ge 2b^2$. A close pair by itself gives no such guarantee about arbitrary cycles.
* **Flat products.** Positive layer counts with $L_{t+1}k=L_t m$, $m,k>0$, give gain $(kb/m)^r$ for $r$ layers at certified distance $b^r$. For $b>1$ and $e^{-K}rb^r\le \log n_r\le e^Krb^r$ at every positive integer $r$, $c_{\rm flat}=\log\gamma/\log b$. For $k>0$, rate one and $m\ge3k$, $kb/m\le b/3$ and $c_{\rm flat}\le1-\log 3/\log b<1$. Uniform cut averaging gives this density for a loopless unit core with distinct attachments per demand, all core cut inequalities, and two added leaves per pair. The cover bounds, distance certificates and existence of suitable covers remain inputs.

## BH26 and ZLL26

For integers $r,s\ge3$ and $2d+1=q=rs$, put $E=(q+1)(q^2+q+1)$. The four-term Koszul count is exactly $a=E/4-(r+s)(q^2+1)/8$, with $0<a<E/4$. This counts retained monomials. Identification with the entire compatible code space would require a separate argument. For odd $q\ge3$ with integral degree $d=(q-1)/2$, the untwisted monomial count is $((q+1)/2)^3<E/6$; as a real polynomial inequality, $((q+1)/2)^3<E/6$ holds for every real $q\ge3$. Independent finite-field elimination on every prime power through 9 makes 9 the first order passing the dual-degree test in this family. Lean checks the numerical thresholds using the supplied small even-field dimensions.

| Distance certificate | Gain or strict ceiling | Binary exponent |
|---|---:|---:|
| BH26 retained count, raw $b=5$ | $5a/(E-a)<5/3$ | $<0.1587$ |
| BH26 retained count, padded $b=7$ | $7a/(E+a)<7/5$ | $<0.0865$ |
| Causal order 9, 157 demands, 175 deletions | $157/147$ | $<0.0205$ |
| Same with 314 leaf edges | $1099/1049$ | $<0.0120$ |
| ZLL26 signed-swap depth model | $\le5/4$ | $<0.0805$ |

The first two gap bounds are attained in the limit along the square-count formula $r=s\to\infty$. The order-9 rows use the causal counts as inputs. The raw row does not assert eligibility for a distinct-leaf tensor construction.

For the wire ledger $(N(D+1)+2k)/(N(D+1)+4g_F)$, assume $k>0$, $N\ge2k$, $g_F\ge0$. Depth $D\ge1$ gives $3/2$. Pair-local sequential swaps need at least $3k$ gates. Even with workspace, a signed swap between distinct registers holding for every initial register assignment needs at least three parallel layers in which each target receives at most one elementary integer shear per layer and controls remain unchanged. With $b\ge D+1$, the ledger is at most $1+1/(D+1)\le5/4$. Its exponent envelope tends to zero for $D\to\infty$, in particular **if** $D_h\ge12T_h$. This lower bound on depth does not follow from an upper bound on compiler phases. Backward span one adds exactly two to unmarked temporal length. A shortest-distance upper bound needs a feasible unmarked bypass. For $T_h=2\cdot3^{2^h}$ and $b_h=5^{2^h}$, the HWZ inequality $24T_h<b_h$ first holds at $h=3$, with $314928<390625$.

## Uniform product demand

* For $\alpha>0$ rational, **ProductLiLi** asks only that a width-$n$ single-pass vector code on a finite Track 71 graph of degree at most four, with injective input and output banks and $n>0$, yield a flow of $(1/\alpha)/n$ per ordered pair. Parallel shifts supply this code on the compiled circuit graph. Every Track 71 Boolean circuit computing all shifts then obeys $n(\lfloor\log_3(n/4)\rfloor+1)\le8\alpha S$ for $n\ge4$. A gap on one matching alone does not refute this premise.
* On a finite unit multigraph with $k,d>0$, the all-cut bound and absence of any source-to-sink walk shorter than $d$ imply $R\le |E|/(kd)$. Given nonnegative Track 71 routes respecting capacities with both margins $R$, cyclic copies scaled by $1/k$ deliver exactly $R/k$ per product pair. This matches the inherited rate, giving ratio one for those witnesses when $R>0$. Equality of the **new optima** would require further upper bounds.
* For every binary width $c\ge1$, the butterfly and barrel shifter have exact undirected flow optima 1 on each shift and 2 on uniform product demand. The pure-control Walsh DAG generates all $2^c$ characters using $2^c-c-1$ XORs with a free zero wire and free fan-out.
* For $k\ge0$, $N>3k$ and $g_F\ge1$, the product ledger satisfies $N(M+1)+2k/N<N(M+1)+2/3<N(M+1)+4g_F$. This is an arithmetic obstruction for the stated charge assignment. For deterministic zero-error protocols on a common finite alphabet of size at least two, if no sink is reachable within $T$ uncut hops from any source, $k\le2fT$ even with two full-duplex symbols per cut edge per round. Thus all-shift delivery cannot meet $k>24fT$ under that distance hypothesis.
