# Track 77 · Proof guide

Every name below is relative to `RhoFloor.Track77`. The [umbrella](../../../RhoFloor/Frontier/Track77.lean) exports `track77_master_capstone`. Each of its 123 conjuncts is the full type of a public component theorem. The [audit record](TRACK77_LEAN_STATUS.md) describes the independent checks of the types and witnesses.

## 10C-3 · Close terminals and aligned shortcuts

In [Reach](../../../RhoFloor/Frontier/Track77Reach.lean), `Reach A S t v` allows at most $t$ steps, including waits. Induction gives `reach_mono`, `reach_map` and `reach_join`. For `terminal_proximity` the vertex type can change with the level. Start with distinct sources joined in at most $\delta$ steps. Each inner-copy map must preserve edges, carry the sources to sources and keep distinct sources distinct. Its image carries the witnessing walk, so the minimum source distance remains at most $\delta$.

For a cycle of $2s$ incidences, suppose there are physical junctions $p_0,\ldots,p_s$ and each successive pair is joined in at most $\delta$ steps. Then `cycle_shortcut` concatenates these walks using at most $s\delta$ steps. If every walk from $p_0$ to $p_s$ takes at least $b^2$ steps, `aligned_girth` yields $2b^2\le(2s)\delta$. The bound is quadratic in $b$ for fixed $\delta>0$. It concerns aligned shortcuts. An arbitrary incidence cycle can have the wrong session types, orientation or endpoints. In particular, the existence of one close pair need not make every transition cheap.

## 10C-4 · Addition chains and the binary exponent

[Chains](../../../RhoFloor/Frontier/Track77Chains.lean) represents a heavy spine by its lighter-parent exponents. [Tensor](../../../RhoFloor/Frontier/Track77Tensor.lean) constructs this list from a topological `AdditionChain`. Node zero has exponent one. Each later exponent is the sum of two earlier exponents, larger one listed first. Only the finite prefix through the node under study is used. `spine_laws` proves legality, degree agreement and positivity by strong induction, including the case of repeated indices.

Let $S$ be the sum of internal exponents along the spine. Extending exponent $p$ by $0<q\le p$ adds $p+q$ to $S$ and $q$ to the degree. Thus $S+2-2E$ increases by $p-q$ with initial value zero. The exact inequality and its equality criterion are `degree_step`, `spine_optimal` and `balanced_degree`. For $E>1$, `unique_minimum` and `addition_chain_optimal` give $S/(E-1)\ge2$, with equality exactly for equal-parent splits at every visited step. This criterion refers to exponent equality along the selected spine. It does not distinguish graphs or unused DAG nodes.

For a block of degree $E$ and cost $S$ repeated $j$ times, `block_accounting` and `repeat_cost` give degree $E^j$ and cost $S(E^j-1)/(E-1)$ for $E>1$. Division by $E^j$ proves `repeat_limit`. `example_factors` gives 2 for doubling and $5/2$ for tripling. `fixed_base` and `fixed_base_limit` give cost $j(j+3)/2$ at degree $j+1$. `fibonacci_cost` sums $F_3,\ldots,F_{j+2}$ to $F_{j+4}-3$. Dividing by $F_{j+2}$ and taking the consecutive-ratio limit gives `fibonacci_limit`. For $\varphi>1$ satisfying $\varphi^2=\varphi+1$, `fibonacci_factor` gives $\varphi/(\varphi-1)=\varphi+1>5/2$. A finite initial imbalance followed by doubling may still have limiting factor 2.

For a size statistic $L$, `spine_growth` assumes each step pays at least $E_i\log b-K$ above its heavy parent. It proves $L_i\ge L_0+S\log b-\operatorname{depth}K$. An arbitrary spine need not have logarithmic depth.

In [Cuts](../../../RhoFloor/Frontier/Track77Cuts.lean), the edge and demand sets have separate finite indices. Each edge and each demand has distinct endpoints. The weights may be real. For every vertex assume $R$ times its singleton demand is at most its singleton capacity. `singleton_total` sums a weight twice. `singleton_bound` cancels the factor two to give $RW\le C$ for total demand $W$ and capacity $C$. `singleton_gap` gives $\gamma=RWb/C\le b$ for $C,b>0$. With $b>1$ and $0<\gamma\le b$, `binary_ceiling` bounds the log ratio by $1/2<1$ and its half by $1/4$. `network_ceiling` combines these under $C>0,RW>0,b>1$.

In [Growth](../../../RhoFloor/Frontier/Track77Growth.lean), `square_recursion` gives $a_j=a_0^{2^j}$ and $\log a_j=2^j\log a_0$ whenever $a_{j+1}=a_j^2$. Write $L_j=\log\log n_j$. `CoverGrowth` means $|L_{j+1}-L_j-2\log b_j|\le K$. For $n_j>1,b_j>0$, `cover_growth_of_bounds` derives this from

$$e^{-K}b_j^2\log n_j\le \log n_{j+1}\le e^K b_j^2\log n_j.$$

If distances square, `growth_error` gives $|L_j-2^j(2\log b_0)|\le |L_0-2\log b_0|+jK$. The error divided by $2^j$ tends to zero by `binary_growth`. If gains also square and $b_0>1$, `binary_exponent` divides the limits. `tensor_ceiling` adds $0<\gamma_0\le b_0$ and proves both ceilings, including the limit with denominator $2L_j$ used for near-linear girth. These are implications of the size law. The construction of covers and subdivision graphs is outside the proof.

## 10C-5 · Flat amplification and a uniform random cut

With $L_0>0$, $m,k>0$, and $L_{t+1}k=L_t m$, the first layer has $L_0k$ demands and the last layer has $L_{r-1}m$ physical edges. At distance $b^r$, `flat_accounting` gives gain $(kb/m)^r$ for every $r\ge1$. For positive integers $r$, `flat_growth` assumes
$|\log\log n_r-r\log b-\log r|\le K$. Since $\log r/r\to0$, division by $r$ gives $\log b$. For $b>1$ and gain $\gamma^r$, `flat_exponent` gives $\log\gamma/\log b$. `flat_cover` supplies the size hypothesis from $e^{-K}rb^r\le\log n_r\le e^Krb^r$. The physical distance guarantee and the layered cover are hypotheses.

Flip the color at exactly one endpoint of a fixed nonloop pair. This involution exchanges crossing and noncrossing colorings, proving `uniform_cut_count`. Summing gives `averaged_cut`. For a finite loopless unit core and $k$ pairs with distinct attachments within each pair, assume the demand of every cut is at most its capacity. Then `random_core_density` gives $m_{\rm core}\ge k$. Adding two leaf edges per demand gives $m=m_{\rm core}+2k\ge3k$. For $k>0,b>1$, `dense_seed_flat` bounds $kb/m$ by $b/3$, and `flat_ceiling` bounds the exponent by $1-\log3/\log b<1$. `leaf_seed_ceiling` combines the two arguments. The hypotheses are for unit rate and unit demands.

## 10C-1 and 10C-2 · Koszul counts and exact logarithmic certificates

[Hilbert](../../../RhoFloor/Frontier/Track77Hilbert.lean) uses $T(x)=(x+1)(x+2)/2$. `tri_choose` identifies $T(n)$ with $\binom{n+2}2$ on natural degrees. The count for two excluded leading monomials $X_0Y_0^r$ and $X_1^sY_1$ is

$$a=T(d)^2-T(d-1)T(d-r)-T(d-1)T(d-s)+T(d-r-1)T(d-s-1).$$

For natural $r,s\ge3$ and $2d+1=q=rs$, `koszul_odd` checks $d\ge r+1,s+1$, so all arguments are nonnegative. Expanding gives `koszul_identity` with $E=(q+1)(q^2+q+1)$,

$$a=E/4-(r+s)(q^2+1)/8<E/4.$$

`retained_positive` uses $r+s\le rs$. For $0<a<E/4$, `bh_ceilings` bounds $5a/(E-a)<5/3$ and $7a/(E+a)<7/5$, then applies log monotonicity. `bh_odd_seed` substitutes the natural-degree identity. `square_share_limit` squeezes the share for $r=s=x>0$ between $1/4-1/x$ and $1/4$. `square_gap_limits` applies the continuous ratio formulas to this share. The limiting counts do not imply existence of a matching sequence of causal codes.

For the untwisted quotient `untwisted_count` gives $T(d)^2-T(d-1)^2=(d+1)^3$ for natural degree $d$, matching $((q+1)/2)^3$ at integral $d=(q-1)/2$ for odd $q\ge3$. As a real polynomial inequality, the slack $E/6-((q+1)/2)^3=(q+1)(q-1)^2/24$ is positive for every real $q\ge3$ by `untwisted_failure`. `small_thresholds` checks the supplied even-order values $1,9,82$ at $2,4,8$, and the first possible factorization $3\cdot3=9$ with $166>910/6$. The independent verifier solves one linear equation per incidence on the two adjacent vertices' polynomial coefficients. It checks all field automorphisms and every smaller degree of a dual pair at $q=2,3,4,5,7,8,9$. The order-9 self-dual dimensions are 131 untwisted and 166 twisted. This establishes the finite table computationally. A general equality between the whole compatible space and the polynomial quotient is unnecessary here.

`pg9_causal` uses $910-175=735$ physical edges, $157$ demands and $314$ extra leaf edges after padding. These are certificate inputs. The gain $157/147$ uses distance 5 and the padded gain $1099/1049$ uses distance 7. These quantities compare a rate-one code to a hop-count upper bound for flow. They cannot serve as upper bounds on the optimum coding gap without more information.

In [LogBounds](../../../RhoFloor/Frontier/Track77LogBounds.lean), `log_certificate` uses positive natural $a,d,q$, natural $b>1,p\ge0$, $a^q<d^qb^p$ and $p\le2qt$ to prove $\log(a/d)/(2\log b)<t$. The integer comparisons are kernel reductions.

| Theorem | $a/d$ | $b$ | $(p,q)$ | $t$ |
|---|---:|---:|---:|---:|
| `bh_raw_numeric` | $5/3$ | 5 | (166,523) | 0.1587 |
| `bh_pad_numeric` | $7/5$ | 7 | (23,133) | 0.0865 |
| `pg9_raw_numeric` | $157/147$ | 5 | (5,122) | 0.0205 |
| `pg9_pad_numeric` | $1099/1049$ | 7 | (3,125) | 0.0120 |
| `wire_numeric` | $5/4$ | 4 | (33,205) | 0.0805 |

## 10C-6 · Reversible layers and the wire ledger

In [Swap](../../../RhoFloor/Frontier/Track77Swap.lean) the upper and lower shears act on integer pairs. `two_shear_diagonal` checks both basis vectors for the four products of two shear types. At least one diagonal entry is 1. `signed_swap_minimum` excludes lists of length zero, one or two and `three_shears` realizes $(x,y)\mapsto(-y,x)$ by lower 1, upper $-1$, lower 1.

The separate parallel argument allows arbitrary additional workspace registers and requires the signed-swap output equations to hold for every initial register assignment; in each layer each target receives at most one elementary integer shear and controls remain unchanged (one unchanged control may feed several targets). If diagonal $i$ vanishes after two layers, the control $p$ used by the second layer on $i$ had to acquire input $i$ in the first layer. Therefore $i$ was unchanged there and $p$ became $x_p+c x_i$. Both swapped diagonals vanish, so $j$ was also unchanged, forcing $p\ne j$. The final $i$ cannot depend on $j$, contradicting the signed swap. This proves `two_layers_impossible`. Padding shorter lists by idle layers yields `signed_swap_depth`.

In [Wire](../../../RhoFloor/Frontier/Track77Wire.lean), signed spans obey $|z|=z+2\max(-z,0)$. `temporal_identity` sums this identity. With net change $D+1$, backward span one and an unmarked route whose span bounds the distance above, `unit_bypass` gives distance at most $D+3$. A backward step alone does not produce a route free of marked ports.

Take $k>0$, $N\ge2k$, $g_F\ge0$. `wire_base` gives the ledger bound
$[N(D+1)+2k]/[N(D+1)+4g_F]\le1+1/(D+1)$ for $D\ge0$.

1. `tier_one` gives $3/2$ for $D\ge1$.
2. `tier_two` sums $k$ pair-local swap implementations, hence $M\ge3k$ and the bound $1+1/(3k+1)$ for the sequential ledger. No direct-sum lower bound for arbitrary mixed sequential circuits is used.
3. `wire_exponent` requires $D\ge3$, $b\ge D+1$, $0<\gamma\le1+1/(D+1)$. Thus $b\ge4$, $\gamma\le5/4$ and the exponent is at most $\log(5/4)/(2\log4)<0.0805$. `tier_three` obtains the depth premise from a signed swap on two distinct indices and uses the ledger as $\gamma$.
4. `tier_four` proves decay of the exponent envelope for $D\to\infty$. `hwz_depth_limit` applies it when $D_h\ge12T_h$. The compiler's upper bound on phases is insufficient to infer this lower bound. `hwz_threshold` checks $T_h=2\cdot3^{2^h}$ and $b_h=5^{2^h}$ for $h=0,1,2,3$. The first three levels fail $24T_h<b_h$, and level three gives $314928<390625$.

## 10B-1A · The Track 71 circuit reduction

[Product](../../../RhoFloor/Frontier/Track77Product.lean) imports [Track71AFKL](../../../RhoFloor/Frontier/Track71AFKL.lean). A `ProductProtocol` has an arbitrary independent Boolean message matrix and an $n$-bit broadcast at each node. `parallelShifts` runs coordinate $k$ on the slice $m_{i,i-k}$. Each coordinate obeys the same strict time order and obtains only its local inputs and earlier neighbors' broadcasts. Output $j$ reads coordinate $i-j$ to recover $m_{ij}$. This costs $n$ bits per edge for one bit per ordered pair, giving rate one at weight $1/n$. `circuitProduct` and `shift_universal_product` specialize the construction to `BoolCircuit.shiftProtocol`.

`ProductLiLi α` quantifies over finite Track 71 graphs of degree at most four, $n>0$, injective input and output maps, and this vector protocol. It requires a Track 71 `MCFlow` at pair rate $(1/\alpha)/n$. For $4\cdot3^d\le n$, `product_distance` sums `Track71.row_distance` over inputs. If $L$ is the total clipped distance, $n^2(d+1)\le2L$. Under `ProductLiLi α` and rational $\alpha>0$, `Track71.flow_capacity` and the compiled edge bound give $L/(\alpha n)\le4S$. Cancelling proves `product_afkl`. For $n\ge4$, choosing $d=\lfloor\log_3(n/4)\rfloor$ gives `product_afkl_log`. The comparison itself is an open hypothesis.

## 10B-1B · BFS cuts and cyclic superposition

`bfs_spec` identifies the cut side with reachability from a set containing all sources. If an undirected edge crosses cut $r$, both endpoints are reachable at every $t>r$ by taking one additional hop. Thus `bfs_disjoint` and `bfs_charge` charge any edge at most once. For a finite unit multigraph, $k,d>0$, no sink reachable at any $r<d$, and the demand cut inequality at rate $R$ for every coloring, `bfs_barrier` sums $kR$ over $d$ cuts and obtains $R\le|E|/(kd)$.

[Superposition](../../../RhoFloor/Frontier/Track77Superposition.lean) assumes a `Transport`, namely nonnegative Track 71 route lists with row and column masses $R$ and loads bounded by $c(e)$. For $k>0$, `split_mass` and `split_load` divide both quantities by $k$. In copy $r$, route from $i$ to the local sink $j-r$ for global output $j$. The copy tag keeps capacities separate. By `cyclic_average` the sum over $r$ permutes a row, giving $R/k$ per pair. `superpose` checks edge and port budgets, and `cyclic_collapse` packages the flow. `matched_rate` proves the inherited-to-routed ratio is one when $R>0$. No maximum-flow decomposition or upper bound on the new network's coding optimum is assumed to follow from averaging.

## 10B-1C · Exact undirected flow separation

[Fabric](../../../RhoFloor/Frontier/Track77Fabric.lean), [Parity](../../../RhoFloor/Frontier/Track77Parity.lean) and [Switches](../../../RhoFloor/Frontier/Track77Switches.lean) use $m+1$ stages, $m\ge0$. A stage either stays on the same wire or translates by $g_t$ in a finite abelian group $G$. The control-word translation map `offset g` is bijective onto $G$, so $n=|G|=2^{m+1}$. A parity homomorphism sends $g_0$ to one and all later translations to zero. `Fabric.all_pairs` identifies control-word indexing with all ordered pairs. `Fabric.Feasible` uses signed edge variables with absolute load at most one and tests conservation against every vertex potential. Point indicators recover the ordinary nodal balance equations.

* `Fabric.position_step` and `Fabric.position_end` describe forward paths by partial sums. `Fabric.route_conservation` telescopes the potential changes. `Fabric.routing` uses the fact that each prefix translates the whole input bank bijectively. `Fabric.unit_primal` routes a shift at rate 1. `Fabric.half_words` pairs words by toggling the selected bit. `Fabric.uniform_primal` routes all ordered pairs uniformly at rate 2 (that is, $2/n$ per ordered pair).
* For bit $b$, color every positive layer by parity, and shift the layer-zero color by $1-b$. The unit prices are exactly the $n$ first-layer edges of type $b$. `Fabric.endpoint_parity` and `Fabric.separates` prove separation for shifts with low bit $b$. `Fabric.price_bounds` bounds absolute potential differences, including reverse traversals. `Fabric.total_price` and `Fabric.parity_dual` give $\sum_{k:k_0=b}r_k\le1$. `Fabric.shift_upper`, `Fabric.uniform_upper` and `Fabric.exact_separation` match both primals.
* `Fabric.cube_offset` realizes XOR by coordinate vectors. `Fabric.digits_step` and `Fabric.digits_spec` prove that binary words encode distinct numbers below $2^{m+1}$. `Fabric.stride_offset` realizes cyclic shifts by powers of two modulo this order. `Fabric.butterfly_barrel` instantiates both families.

## 10B-2B · Pure-control Walsh generator

[Walsh](../../../RhoFloor/Frontier/Track77Walsh.lean) addresses wires by subsets of the $c$ input indices. Zero and singleton supports are free. `gate_address` and `xor_gate_count` count the remaining supports as $2^c-c-1$. With free fan-out each support has one gate. `pivot_mem`, `xor_earlier` and `xor_gate_rule` give its two inputs, the least selected coordinate and the remaining support of strictly smaller size. Addition is in $\mathbb Z/2$. Induction gives `walsh_character` and `walsh_dot`. `walsh_generator` supplies the count and values simultaneously, including the degenerate zero-width case.

## 10B-3A and 10B-3B · Wire inversion

`product_wire_collapse` assumes $k\ge0$, $N>3k$, $g_F\ge1$. It proves $N(M+1)+2k/N<N(M+1)+2/3<N(M+1)+4g_F$ for arbitrary real $M$. The product expression charges exactly $k$ pairs two units each at weight $1/N$. Concluding a true shortest-path upper bound would require the corresponding paths for every pair.

In [Cone](../../../RhoFloor/Frontier/Track77Cone.lean), `Protocol` models deterministic state histories. Initial states agree off the sources. Equal local and uncut-neighbor states plus equal cut transcripts force equal next states. Even the entire transcript may be visible. Recovery requires that equal final state at a destination implies equal source symbol. `cone_induction` propagates equality outside the uncut reachable set. If no sink is reachable in $T$ steps from any source, `trace_injective` forces the full independent input into the cut transcript. For a common finite alphabet of size $a>1$ and $\ell$ lanes, `light_cone` compares $a^k$ to $a^{\ell fT}$. Thus $k\le\ell fT$. For $k>0$ and all cyclic shifts, `shift_impossible` uses even the identity shift to contradict $k>24fT$ at $\ell=2$. The stronger cross-distance condition is necessary for this reasoning. Own-pair distance alone does not supply it.
