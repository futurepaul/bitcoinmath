# Round 62L-D · Lane 60F common-law continuum certificate

The [Lean file](../../RhoFloor/Frontier/Round62L/Lane60FCommonLaw.lean) proves the price certificate in 60F (13)–(15) at $v=3111/5000$. One fixed independent pair of discrete laws works for **every real bin** in $[0,24440/100000]$. Its scaled split supremum is $-744$, approached only as $d$ decreases to 0.106 from larger bins. No real bin attains it.

The file covers the price portion of [the plan, §4](../meta/round61_d_lean_certificate_bridge/LEAN_CEMENT_PLAN.md#4-f--a-common-law-for-universal-composition). The probabilistic and formula-complexity arguments needed to deduce a bound on protocol leaves remain outside this certificate.

## What Lean checks

- The integer recurrence starts at zero and visits all 245 sites from 0 through 24400 in steps of 100. It discards empty rows and completes the second law at 24440. In mass and first-moment units the pre-cap pairs are $(10000000,24079134500)$ and $(530000,11155964800)$. The final y moment is 242602764800. Each retained row carries positive total mass. The weights in each column are nonnegative and sum to one after normalization. Positive x weights occur at or below 19000, positive y weights at or above 19100.
- The two cuts sum indicators $1_{t/o<d}$ and $1_{t/o\le d}$. The first gives the price at a tie. The second gives the limit from the right. The literal product expectations agree with the marginal formulas. The sweep checks the strict prefix, adds the row, then checks the closed prefix except at the cap. Sortedness justifies reusing the accumulator. The number of tested sides is $234+233=467$.
- Singleton and regular are constant. Mixed and split are affine on every gap, including its upper tie. Their common slope is $-2+2\Pr(y<d)\le -947/500<0$. A finite maximum over the atom locations at or below a real bin gives either a tie or the preceding atom. This proves the continuum bound. A separate neighborhood argument identifies the actual right limits.
- With $S=2oB_*=2000000000000$, arbitrary nonnegative weights of total at least one, and four arbitrary bins in range, Lean proves $\sum_{r=0}^3 x_rP_r(d_r)\le -744/S=-93/250000000000<0$.

## Theorem inventory

Line numbers refer to `Lane60FCommonLaw.lean`, namespace `RhoFloor.Frontier.Round62L.Lane60F`. There are 49 theorem declarations, including 12 private lemmas. The recurrence is at lines 51–68, the integer prices and sweep at 89–109, and the four real prices at 288–291.

| Part | Theorem names and declaration lines |
| --- | --- |
| Integer replay | `replay` 113, `totals` 121, `validate_sound` 126, `support_sorted` 141, `support_legal` 144 |
| Prefix invariants | `collect_congr` 147, `collect_none` 157, `sweep_sound` 169, `sum_stat` 201, `indicator_sums` 217 |
| Probability laws | `loc_lt` 229, `loc_le` 232, `loc_zero` 235, `loc_cap` 236, `probability_laws` 238 |
| Expectation identities | `before_grid` 271, `through_grid` 274, `expect_add` 301, `expect_const` 305, `product_separable` 309, `expect_jump` 319, `averaged_prices` 331 |
| Integer to real | `scale_pos` 364, `constant_prices` 366, `scaled_mixed` 374, `scaled_split` 382, `comparison` 396, `row_sound` 405, `finite_certificate` 419 |
| Gaps and limits | `fixed_indicators` 434, `active_mass` 438, `affine` 457, `interval_slope` 466, `interval_monotonicity` 478, `right_limits` 493 |
| Continuum | `distinguished_sites` 514, `cover` 518, `continuum_reduction` 535, `varying_prices` 556, `continuum` 567, `strict_mixture` 574 |
| Extremizers | `mixed_maximum` 592, `control_prefixes` 615, `split_bottleneck` 622, `split_runner_up` 636, `split_supremum` 644 |
| Controls and further arithmetic | `capacity_identity` 666, `failing_control` 671, `Headroom.dual_arithmetic` 708 |

## What Lean Tightened / Exposed for Round 63

### Where each slack is paid

| Price | Scaled supremum | Unscaled supremum | Maximizing side |
| --- | ---: | ---: | --- |
| Singleton | −6561731000 | −0.0032808655 | Every bin and every allowed limit |
| Regular | −76201400 | −0.0000381007 | Every bin and every allowed limit |
| Mixed | −752161731000 | −0.3760808655 | Zero tie and zero right limit. Zero is the unique real maximizer. |
| Split | −744 | −0.000000000372 | Only the right limit at 10600/100000 |

At 10600, the x prefix mass increases from 8888638 to 8902117 and its moment from 7687833500 to 7830710900. The y prefix is zero on both sides. The 13479 new units lift the scaled split price from **−4000136616 at the tie** to **−744 on the right**. Immediately afterward the slope is −2. The runner-up is −984 at the right limit of 6800/100000. Lean checks the bound −984 on every other tested side. The jump at the cap is excluded because there is no larger admissible bin.

Restoring the 59F energy capacity changes the price by $2(\gamma-d)(1-\Pr(x<d))$, including the change to the low charge. At $d=10^{-5}$ the resulting price is $+126070080860/(oB_*)$. This is a failure of the old capacity with this law. The [59F converse](../blueprints/seam_59f_universal_comp_past_0616k_and_b2_formulas/SEAM_REPORT.md#L368) addresses its own price system.

### Quantifier order

Choose one law before choosing bins or mixture weights. For a fixed nonnegative branch and fixed bins, each threshold pair gives a bound on the same branch. Average those log bounds with the common law, then bound each coordinate uniformly over its possible bin. In [60F Loop 3](../blueprints/seam_60f_past_two_threshold_06212_and_dense_parity_b2/SEAM_REPORT.md#L311), fix the low positions, their bases and the other free positions before summing retained tuples. Equation (11) permits the free supremum inside that sum. Integrate fixed low bases afterward. A common maximizing free setting across tuples would require an additional argument.

### Lifting the same weights

Keep every nonterminal atom and its weight fixed. Increase $v$ by $\delta$, move the terminal y atom with $\gamma=2v-1$, and keep $\epsilon$ fixed. At each fixed interior side, with active fractions $F_x,F_y$, the derivatives of the four prices are
$$
3,\quad 6+2(1-0.053),\quad 9-5F_y,\quad 8-F_x-5F_y.
$$
The final decreasing interval merely extends. At the split bottleneck the last derivative is 7.1097883, giving exact headroom
$$
\delta_* = 744/(S\cdot7.1097883)=93/1777447075000
\simeq 5.2322233\cdot10^{-11}.
$$
All other split sides gain at most $8S\delta_*<984$ scaled units, and the other three coordinates have ample slack. This is the threshold for a strictly negative uniform margin. At equality the split supremum reaches zero.

### Tuning the law

**Auxiliary exact arithmetic.** With $\epsilon=2/100000$ and $\gamma=2v-1$, a finer product law reaches **0.622225**. An ordered coupling reaches **0.62246370**. These are price certificates from the integer replay below, separate from the Lean continuum proof for the original law.

Use $o=10^8, B_*=10^{10}, E=2000$. Subtract a reserve $R$ from the available split slack before allocating new mass. In the product run, allocate x first and then the nonterminal y mass as in (14). In the coupled run, put all $Q=500499500$ units of nonterminal y mass at zero and charge that jump **before** allocating x at zero. Pair those units with the same amount of the 7083890615 units of x at zero. Pair every remaining x with $y=\gamma$. This is a single ordered joint law. Independently redrawing its two marginals would violate $x\le y$. The averaged prices depend only on the marginals by additivity.

| Law | Grid spacing | Tested sides | Scaled maxima in order, scale $2\cdot10^{18}$ |
| --- | ---: | ---: | --- |
| Product | $10^{-6}$ | 465095 | (−37976572160800, −364642718800, −751937976572160800, −20000000800) |
| Ordered coupling | $2\cdot10^{-7}$ | 2285309 | (−37951408120, −46198668120, −641774604573558120, −2000000400) |

The replay uses exact integers with a common denominator. It advances prices by their affine change, checks the slack against the prefix formula, and adds each jump at fixed bin location. The last step goes to the cap tie. The same affine argument extends these comparisons to all real bins.

<details>
<summary>Reproduce both auxiliary runs with Python 3</summary>

```python
def replay(V, h, Q, R, coupled):
    O, B, E = 10**8, 10**10, 2000
    G = 2*V - O
    A = 2*O - V + 2*E
    X = Y = M = N = sides = 0
    mixed = (5*V + 2*G + 2*E - 4*O)*B  # add full M at the end
    split = (4*V + 2*G - 4*O)*B
    mmax, cmax = mixed, split
    last_x, first_y = -1, G
    for t in range(0, G, h):
        if t:
            mixed -= 2*h*(B-Y)
            split -= 2*h*(B-Y)
        D = A - 2*G + 2*t
        assert -split == (4*O-4*V-2*G+2*t)*B - A*X-M-D*Y-N
        dy = Q if coupled and t == 0 else 0
        slack = -split - R - (D+t)*dy
        dx = min(B-X, slack//(A+t)) if X < B else 0
        if not coupled and X == B:
            dy = min(Q-Y, slack//(D+t))
        assert min(dx, dy, slack) >= 0
        if not t:
            x0 = dx
        if dx:
            last_x = t
        if dy:
            first_y = min(t, first_y)
        if dx + dy:
            sides += 2
            mmax, cmax = max(mmax, mixed), max(cmax, split)
            X, Y, M, N = X+dx, Y+dy, M+t*dx, N+t*dy
            mixed += (D+t)*dy
            split += (D+t)*dy + (A+t)*dx
            mmax, cmax = max(mmax, mixed), max(cmax, split)
        if X == B and Y == Q:
            mmax = max(mmax, mixed - 2*(G-t)*(B-Y))
            cmax = max(cmax, split - 2*(G-t)*(B-Y))
            N += G*(B-Y)
            sides += 1
            break
    assert X == B and Y == Q and 0 < Q < B
    assert (x0 >= Q and first_y == 0) if coupled else last_x <= first_y
    maxima = [(3*V+2*E-2*O)*B + M + 2*O*Y,
              (6*V+4*E-4*O)*B + M + N, mmax + M, cmax]
    assert max(maxima) < 0
    return sides, x0, [2*n for n in maxima]

print(replay(62222500, 100, 546500000, 10**10, False))
print(replay(62246370, 20, 500499500, 10**9, True))
```

</details>

### Why a third repricing would have to change the inequalities

For arbitrary ordered laws at the given $\epsilon$, the supremum of feasible exponents for **(13) alone** lies between **0.62246370 and 0.62246371**. The gap is $10^{-8}$. Here is an analytic upper bound. Lean checks its final rational comparisons in `Headroom.dual_arithmetic`. The weighted integration and calculus in this section are on paper.

Write $u$ for a candidate exponent, $g=2u-1, e=\epsilon, A=2-u+2e, D=4-4u-2g$. Take $T=0.22855<g$, a positive coefficient $l$, and $K=1+l$. Combine the regular price, $l$ times the singleton price, and the integral of the split price against the positive density
$$
 w(d)=\frac{K(A+T)}{(A+d)^2},\qquad 0\le d\le T.
$$
Write $W(z)=\int_z^T w(d)\,dd=K(T-z)/(A+z)$ for $z\le T$, zero above it, and $J=(A+T)\log(1+T/A)-T$ with natural log. Then $\int_0^T d\,w(d)\,dd=KJ$. Integrating each atom's strict jumps is legitimate since a single endpoint has zero measure. The functions are bounded, so the same exchange of integrations applies to general laws.

The x-dependent part of this combination is $Kx+(A+x)W(x)\ge KT$, with equality throughout $[0,T]$. The y-dependent part is
$$
 H(y)=y+2l\,1_{y<g}+(A-2g+y)W(y)+2\int_0^T 1_{y<d}\,d\,w(d)\,dd.
$$
At the cap $H(g)=g$. For $T\le y<g$ it is at least $T+2l>g$. On $[0,T]$ it is concave because its interior derivative
$$
 -l+2K(A+T)(g-y)/(A+y)^2
$$
decreases. Thus it suffices to verify $H(0)=2l+K((1-2g/A)T+2J)>g$. With these pointwise bounds the combined price is at least
$$
 L=6u+4e-4+l(3u+2e-2)-DKT/A-2KJ+KT+g.
$$
A positive $L$ contradicts simultaneous nonpositivity. For both rows below Lean checks $0<T/A<1$, the endpoint comparisons, $H(0)-g>9\cdot10^{-8}$ and $L>2\cdot10^{-8}$. The alternating log series truncated after terms eight and nine bounds $J$ between the listed rational endpoints. Use the lower endpoint for $H(0)$ and the upper one for $L$.

| $u$ excluded | $e$ | $l$ | Lower bound on $J$ | Upper bound on $J$ |
| ---: | ---: | ---: | ---: | ---: |
| 0.62246371 | 0.00002 | 0.0282461 | 0.01798973685 | 0.01798975386 |
| 0.622474 | 0 | 0.02826 | 0.01799036086 | 0.01799037787 |

Larger exponents cannot restore feasibility. Clip the thresholds to the smaller cap, retaining bins only through that cap. The strict indicators do not change there. Clipping weakly decreases the regular and singleton prices. In the split price the coefficients of $u,g,e$ for fixed indicators are respectively $4-1_{x<d}-1_{y<d}, 2-2\,1_{y<d}, 2(1_{x<d}+1_{y<d})$, all nonnegative. Clipping an inactive threshold leaves the charge unchanged. The second row therefore excludes 0.622474 even if the entire epsilon toll vanishes.

**Round 63 priority.** The mixed price has coefficient zero in this obstruction. Improving only the mixed branch cannot approach $2/3$. A further empirical repricing must prove a smaller regular, singleton or split factor, or a valid constraint tying their multiplicities together. For a proposed split saving, first integrate it against $w$ on $[0,0.22855]$ and check whether it offsets the positive lower bound. The gain must follow from an inequality on the original sample factors, with the energy operation inside the singleton expectation as in [60F (8)–(10)](../blueprints/seam_60f_past_two_threshold_06212_and_dense_parity_b2/SEAM_REPORT.md#L169). The ceiling applies to the present price tests only.

## Verification

Single-file typecheck from the `rhofloor` directory under Lean 4.36.0, pinned to CPU 6. Bash `time` reported **3.145 s elapsed**, 2.791 s user and 0.338 s system. Exit status was zero, with no warnings or errors. The source scan found zero banned tokens. No project-wide build was run.

```bash
time taskset -c 6 lake --dir "$PWD" env lean \
  -DautoImplicit=false -DrelaxedAutoImplicit=false \
  "$PWD/RhoFloor/Frontier/Round62L/Lane60FCommonLaw.lean"
```

A scratch copy of the complete module with one `#print axioms` command per theorem took 3.282 s elapsed on the same core and flags. The output below includes all private lemmas. The scratch module name appears in their generated names.

```text
'RhoFloor.Frontier.Round62L.Lane60F.replay' depends on axioms: [propext]
'RhoFloor.Frontier.Round62L.Lane60F.totals' depends on axioms: [propext]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.validate_sound' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.support_sorted' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.support_legal' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.collect_congr' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.collect_none' depends on axioms: [propext]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.sweep_sound' depends on axioms: [propext]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.sum_stat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.indicator_sums' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.loc_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.loc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.loc_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.loc_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.probability_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.before_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.through_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.expect_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.expect_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.product_separable' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.expect_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.averaged_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.scale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.constant_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.scaled_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.scaled_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.comparison' depends on axioms: [propext]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.row_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.finite_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.fixed_indicators' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.active_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.interval_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.interval_monotonicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.right_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.distinguished_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Frontier.Round62L.Lane60F.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.continuum_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.varying_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.continuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.strict_mixture' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.mixed_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.control_prefixes' does not depend on any axioms
'RhoFloor.Frontier.Round62L.Lane60F.split_bottleneck' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.split_runner_up' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.split_supremum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.capacity_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.failing_control' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Round62L.Lane60F.Headroom.dual_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
```
