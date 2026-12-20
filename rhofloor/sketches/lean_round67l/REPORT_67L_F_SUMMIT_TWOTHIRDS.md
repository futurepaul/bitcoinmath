# Round 67L F · The two-thirds price system and selector wires

Lean 4.36.0, base `bbf4f5d`. The [single module](../../RhoFloor/Frontier/Round67L/Lane66FPrecolorTwoThirds.lean) has **1,407 lines and 78 theorems** in `RhoFloor.Round67L.Lane66F`. The clean check on CPU 6 exited 0 in **4.814 s** wall time with no diagnostics. The source SHA-256 is `a5d8c6c2a1b46b350e091321457a5863b143abfa081543cfd959c80977156533`.

```sh
time taskset -c 6 lake env lean RhoFloor/Frontier/Round67L/Lane66FPrecolorTwoThirds.lean
```

## Round 68 discovery

**Improving the terminal bound alone cannot move the optimum.** In the [66F price system](../blueprints/seam_66f_closing_twothirds_universal_comp_and_b2_past_privacy/SEAM_REPORT.md), let the four residuals in row order be

\[
 H_0=2v-\gamma-1,\quad S_0=3v-2,\quad
 R_0=5v+2\gamma-4,\quad T_0=4v+4\gamma-4.
\]

Every residual vanishes at \((2/3,1/3)\). Lean verifies three independent ways to certify the ceiling,

\[
 v-2/3=H_0/3+T_0/12=2H_0/9+R_0/9=S_0/3.
\]

The probe's certificate puts positive weight on **heavy transfer** \(2v-\gamma\le1\) and **terminal trimming** \(4v+4\gamma\le4\). The second certificate uses heavy transfer and **released pairs**. The singleton bound is independently tight. There is no single row whose relaxation suffices.

More sharply, `gain_iff` proves necessary **and sufficient** conditions. Allow residuals at most \((H,S,R,T)\) in the displayed units. For \(v=2/3+\varepsilon\), some cap is feasible exactly when

\[
 S\ge3\varepsilon,\qquad 2H+R\ge9\varepsilon,\qquad 4H+T\ge12\varepsilon.
\]

The witness is \(\gamma=1/3+2\varepsilon-H\). Keeping the heavy row forces gains in both pair bounds. Keeping both pair rows forces \(H\ge9\varepsilon/2\) in addition to the singleton gain. Beyond the four rows, `triple_charge` proves a further obstruction. The unchanged larger-block rule charges \(12e\varepsilon\) in fourfold units on \(e\) triples. A strategy aiming for \(m+k\) also needs a new treatment of those coincidences. These are limits of this accounting system.

**The two uses of a budget on the wire side are distinct.** The relation code length in (18) is \(S k^{12}\). The \(d\) of (19) is an average failure budget per piece. Without a description limit, `exact_failure` pins every nonroot pair to the two actual outputs. Only the root can fail. On a single flip, `unrestricted_cost` gives exactly the flipped name's mass, hence \(1/N\) for a uniform name. By `unrestricted_breaks_18`, this strictly violates (18) whenever \(32Q<N^{h-1}\). A useful next target is to control the decoded **local events** while seeking a small (19) budget. The proof of (18) only needs transfer for those events. No general upper bound on (19) follows.

## What the module checks

* **Pre-coloring and (5).** `pool_partition` and `pool_disjoint` exclude the fixed larger-block rows from every color, including the differentiated pool. `row_count` and `pool_size` give the cap from positive row weights. `coloring_multiplicity` counts extensions after splitting the unused rows from the prescribed tuple. Taking \(u+2\ell\) prescribed positions gives the factor \((\ell+1)^{u+2\ell}\). `frozen_empirical` permits arbitrary changes on differentiated bases. `anchor_centering` proves the one-anchor change of law with the unchanged corner retained.
* **(11)–(12).** With copy rows and all other bases fixed, the row type is \(V\setminus K\). `delta_corners` identifies the tensor differences with the signed replacement sum. `row_gram` and `tensor_gram` derive orthogonality. `ordered_count` counts embeddings into a support. `support_identity` proves the vector sum with multiplier \(2^n(|S|)_n\). `change_law`, `relative_energy` and `fixed_pool_reduction` bound the low modes against actual remaining mass and aggregate the high modes under fixed nonnegative weights.
* **(13)–(14).** `charge_marginal` removes exactly one factor from the product. `tags` uses a strict threshold, counts sample positions with multiplicity and leaves zero-mass lists empty. `regular_of_marginals` takes the two good-event estimates, count at most \(6L\) and untagged sample integral at most \(5m_i\). `trimming_core` proves the union and terminal-product bound for adaptive lists. `splitSlot` and `reindex_slot` implement the bijection with one fresh row outside the remaining tuple. `trim_recursion` integrates the good and bad cases, obtaining \(6s\sum_i E_{1,B\setminus\{i\}}+(24sL)^r+N^{-100p}\).
* **Tilt and recursion.** `tilt_bounds` gives the density ceiling 2 and the lower bound \(1-t\). `release_step`, `iterate_releases` and `cutoff_error` bound the recurrence and propagate its error. For depth at most \(p\) and \(1-t\ge N^{-4}\), the explicit error envelope is \((1+12psdN^4)^p(1+6psN^4)N^{-100p}\), with \(d\) the spectral cutoff here.
* **(15).** `summit_binds`, `price_converse`, `feasible_iff` and `no_cap_above` give simultaneous equality, cap uniqueness at equality and exact infeasibility above it. `price_expansion` and `price_discount` prove the coefficients symbolically, including backward shifts of both parameters. With \(z=\ell-r\), `likelihood` proves \(\ell+(u+r)/2+z/2=(u+3\ell)/2\) and bounds both charges by \(a\). The coarse convention charges every terminal slot an extra half power. `finite_bit_budget` uses integer floors and \(p=\lfloor\sqrt{k}\rfloor\). For \(k\ge4\), \(1\le a\le p\), \(3e\le b\), it proves strict negativity including \(au/2\), an explicit \(8pa\) allowance and \(2+\log_2 s\) at order \(p\). This is arithmetic on signed logarithms. Realizing a positive integral cut size still requires sufficiently large \(k\).
* **(17)–(18).** A fixed decoder takes a code and the address. A local event uses two gate codes, one output relation and up to two child relations. `decoder_union` bounds the number of exceptional tables by \(2^{2w+d}(2^d+1)^2\) times the per-event exception count for gate width \(w\) and relation width \(d\). The table is chosen before the cut, payloads and codes. `local_cover` uses rank induction and actual executions. `moment_sum` proves the finite Hölder step at an integer moment \(h\ge2\). `coded_selector_18` specializes the result to \(g^k(X)\) with relation width \(Sk^{12}\). `coded_uniform` derives the uniform name mass from one-word balance.
* **Block control and STOP.** `mask_failure` proves pointwise equality of local events under arbitrary invertible bit masks on both executions. `shared_failure_sum` derives \((2J-1)/N\) for the parity share plus the other block coordinates, with zero contribution at common joins. `block_exclusion` rules out legal masked realizations computing the selector in the strict gap range. For \(Q=2J-1\), `floor_gap` gives the sufficient power test \(32Q^h<N^{h-1}\). `fixed_address_stop`, `stop_needs_two` and `stop_prices` give the one-comparison solution on every payload restriction, the two-outcome minimum on the full cube and costs \(2c,2c^2\).

## Proof boundary

The module proves the finite algebra and conditional inequalities. The orthonormal row expansion and the aggregate approximation-tail estimate are inputs to (11). The sample concentration and dictionary bounds supplying the two marginal estimates and the rare-event budget in (14) are inputs. In applying them, fix the larger-block data and the bases outside the copy tuple, or include those bases in the contracted section descriptions. The proof allows the realized lists to depend on all pools.

For (18) the required table property is the integer-power form of (2) with bracket at most 32 on every decoded event. The finite union step takes a per-event count as input. The replica estimate, asymptotic good-table probability, formula cut construction, and the resulting end-to-end random protocol theorem (1) are outside this module.

## Kernel dependency audit

Temporary dependency queries covered every theorem and were removed before timing. The exact results, grouped by identical output, are below.

| Dependency list | Theorems |
|---|---|
| `[]` | `fixed_address_stop` |
| `[Quot.sound]` | `common_gate` |
| `[propext]` | `shift_children`, `flip_ne`, `constant_gate` |
| `[Classical.choice, Quot.sound]` | `coded_surjective` |
| `[propext, Quot.sound]` | `code_of_legal`, `toggle_twice`, `mask_failure`, `exact_failure` |
| `[propext, Classical.choice, Quot.sound]` | All remaining 68 theorems |
