# Round 62L-E · Lane 58W

[Lean source](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean) · `RhoFloor.Round62L.Lane58W` · Lean 4.36.0

## Result

[The master theorem](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1418) constructs the comparison masks from any supplied even feature rows satisfying the finite hypotheses below. It proves an exact score identity, a bound of fewer than $n^2$ gates **including the top gate**, and the following implication for every real approximant $B$ to the circuit sign table $F$.

$$
    \operatorname{RMS}(F,B)\le e
    \quad\Longrightarrow\quad
    \operatorname{rank}(B)\ge
      \frac{(1-e-\delta)^2}{2(s\tau)^2}.
$$

The factor two accounts for removing the twist. The underlying untwisted matrix bound at line 254 has no such factor. Its numerator is $(\lVert A\rVert_F-\mathrm{err}-\delta)^2$ with error measured in Frobenius norm. Both inversions require a nonnegative gap and a positive denominator. For mean squared error at most $1-\epsilon$, take $e=\sqrt{1-\epsilon}$.

### Finite hypotheses and proof

1. Take $k$ blocks of $m=2p+1$ even masks on a disjoint union of two finite coordinate types. Write $n$ for their total size and $d$ for the smaller side size. Assume $m^k<n$. Each bottom gate reads all $n$ literals with unit-magnitude coefficients and an integer cut. Lines 671–720 flatten the affine top score and count the gates.
2. For distinct product frequencies $a,c$, let $u_a,u_c$ be their XOR lifts. Assume $n-2|u_a\mathbin{\triangle}u_c|\le\Delta<d$ and $n-\Delta\le s(d-\Delta)$. These hypotheses involve the full distances and the side sizes. Lean proves joint injectivity and both restricted load bounds. In a fiber of size $b$ on a side of size $t$, summing the Gram matrix gives $tb^2\le nb+b(b-1)\Delta$. The other side contributes a sum of squares. Thus a nonempty fiber satisfies $b\le(n-\Delta)/(t-\Delta)$. This works for every split meeting the size test.
3. For a finite window $W\subseteq\{0,\dots,p\}$, require $\binom{2p+1}{2l+1}\tau^2\ge1$ for every $l\in W$. Write $q_p=4^{-p}\binom{2p}p$. Pairing inputs at an included bit leaves the tie slice. Double counting the signed table of subsets evaluates its generating polynomial using $(1-X^2)^p$. The level-$2l+1$ coefficient is $(-1)^l q_p\binom pl/\binom{2p}{2l}$, and all even levels vanish. The exact qualifying mass is

   $$
   M_W=\sum_{l\in W}\frac{(2p+1)q_p^2}{2l+1}
       \frac{\binom{2l}{l}\binom{2p-2l}{p-l}}{\binom{2p}{p}}.
   $$

   Lean proves that the full coefficient matrix has norm one, the discarded matrix has norm $\sqrt{(1-M_W)^k}$, and each retained entry has magnitude at most $\tau$. Assume $\sqrt{(1-M_W)^k}\le\delta$, $0\le\tau$, $0<s\tau$, and $e+\delta\le1$.
4. The two-sided probability-normalized Walsh transform takes RMS distance to Frobenius distance and cannot increase rank. For an orthonormal row frame $U$, the projection $P=U^\top U$ satisfies $\lVert PA\rVert_F^2=\sum_{t,j}\langle u_t,A_{\cdot j}\rangle^2$. The proof uses the Gram identity and Pythagoras. It builds the frame for each approximant from an orthonormal basis of its column space, including the zero space. Cauchy–Schwarz on each row support followed by a column count proves the separate-load squared bound $s_r s_c\tau^2$.
5. Before any load estimate the [spectral circuit theorem](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1387) gives

   $$
   \operatorname{RMS}(F,B)\ge
   1-\sqrt{(1-M_W)^k}-\sqrt{2\operatorname{rank}(B)}\,\lVert R\rVert_{2\to2}.
   $$

The finite-field construction of a family with the required bias, the asymptotic binomial estimates and the eventual parameter inequalities remain outside this file. The proof derives the coefficient formula, load counts, error normalization, and circuit transfer from the stated finite inputs. It makes no unconditional asymptotic claim.

## What Lean Tightened / Exposed for Round 63

**Cancellation can make a failing load test useful.** For any positive number of disjoint Walsh blocks of order $s=2^d$, each row and column has exactly $s$ nonzero entries of absolute value one. The Gram matrix is $sI$. Mathlib's Euclidean operator norm is therefore $\sqrt s$, compared with the load estimate $s$. For $s>1$ and any positive projection dimension this strictly improves the projection bound. At fixed positive gap the rank threshold improves by a factor of $s$.

**The exponent for this construction stays the same.** Line 113 proves a ceiling when $\tau=\max_{ij}|R_{ij}|>0$ is attained. Testing a coordinate vector gives $\tau\le\lVert R\rVert_{2\to2}\le s\tau$, so replacing the load estimate increases the rank threshold by at most $s^2$. If the supplied cap is loose, tightening it is a separate source of gain. On a fixed balanced split with $d\ge\eta n$ and $\Delta=o(n)$, the proved fiber bound permits $s=O_\eta(1)$. Spectral cancellation alone can then change the bound by only a constant factor. [Loop 5](../blueprints/seam_58w_walsh_peeled_correlated_ltf_and_depth2_l2_rank_tc0/SEAM_REPORT.md#L202) also gives a matching upper bound of order $2^{\Theta(\log^2 n/\log\log n)}$ at fixed accuracy. That asymptotic upper bound is a source result. A candidate for a larger separation would need a different spectrum or construction. Growing fibers with provable cancellation are worth testing, alongside the cost of retaining enough Fourier mass. The unrestricted depth-two question remains open here.

**The twist costs at most two.** The identity $g(a+b)=g(a)g((a\bmod 2)+b)$ makes residue rows two apart proportional. Two diagonal rescalings of the approximant suffice. Lines 419–444 prove rank at most $2r$, the requested $4r$ corollary, and exact RMS preservation.

**The P2 check must compare scores.** A homogeneous sign gate returns $H\in\{-1,1\}$. With the constant gate returning $Z$, each jump contributes $(g(j)-g(j-1))(H+Z)/2$. At $Z=1$ and masked distance two the correct score is $-1$. Omitting the half produces $-3$. Both signs agree, as [the regression theorem](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L574) proves. The complete homogeneous score identity at line 684 is checked before thresholding for both values of $Z$. The ordinary biased circuit uses unit coefficients on every bottom row. Homogenization has one extra input and an exceptional coefficient.

## Verification

CPU 7 ran Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The 1,450-line source has SHA-256 `89b4c4fb8e67845c215887a9d70a00d7d3c02e19f4a017c8b846581aaf007b5b`. The final single-file run exited successfully with empty diagnostic output. The source scan found zero prohibited tokens. No project build or update was run.

From the repository root the equivalent command is

```sh
taskset -c 7 lake --dir "$PWD/rhofloor" env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$PWD/rhofloor/RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean"
```

| Run | Wall seconds | User seconds | System seconds |
| --- | ---: | ---: | ---: |
| Single-file typecheck | 8.173 | 7.471 | 0.652 |
| Scratch copy with all dependency queries | 8.305 | 7.635 | 0.621 |

The scratch input contained the complete source followed by a fully qualified `#print axioms` command for each theorem and lemma. All 114 results list exactly `[propext, Classical.choice, Quot.sound]`. The raw output follows the inventory.

## Exact theorem inventory

67 theorem declarations and 47 supporting lemmas, ordered by source line.


### Real matrices and projections

| Line | Kind | Name |
| ---: | --- | --- |
| [26](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L26) | lemma | `frob_nonneg` |
| [28](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L28) | lemma | `frob_sq` |
| [31](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L31) | lemma | `frob_gram` |
| [36](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L36) | lemma | `frob_add` |
| [49](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L49) | theorem | `schur_load` |
| [87](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L87) | theorem | `opBound_load` |
| [101](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L101) | lemma | `column_le_opBound` |
| [106](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L106) | theorem | `entry_le_opBound` |
| [113](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L113) | theorem | `cancellation_ceiling` |
| [131](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L131) | lemma | `frame_inner` |
| [136](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L136) | lemma | `frame_gram` |
| [141](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L141) | lemma | `proj_idem` |
| [146](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L146) | lemma | `proj_symm` |
| [150](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L150) | lemma | `proj_gram` |
| [154](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L154) | theorem | `proj_energy` |
| [163](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L163) | theorem | `proj_pythagoras` |
| [170](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L170) | theorem | `spectral_projection` |
| [188](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L188) | theorem | `sparse_projection` |
| [195](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L195) | theorem | `column_projection` |
| [218](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L218) | theorem | `spectral_error` |
| [236](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L236) | theorem | `sparse_error` |
| [243](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L243) | theorem | `sparse_rms` |
| [249](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L249) | lemma | `invert_capture` |
| [254](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L254) | theorem | `sparse_rank` |

### Boolean characters and signed blocks

| Line | Kind | Name |
| ---: | --- | --- |
| [275](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L275) | lemma | `sign_sq` |
| [279](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L279) | lemma | `g_sq` |
| [281](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L281) | lemma | `chi_sq` |
| [283](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L283) | lemma | `chi_comm` |
| [286](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L286) | lemma | `xor_weight` |
| [298](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L298) | theorem | `even_mask_twist` |
| [309](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L309) | lemma | `chi_xor` |
| [320](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L320) | lemma | `chi_prod` |
| [326](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L326) | theorem | `walsh_orthogonality` |
| [352](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L352) | lemma | `blocks_support` |
| [359](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L359) | theorem | `blocks_loads` |
| [365](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L365) | lemma | `blocks_gram` |
| [379](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L379) | theorem | `blocks_norm` |
| [385](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L385) | theorem | `cancellation_gain` |

### Twist rank and gates

| Line | Kind | Name |
| ---: | --- | --- |
| [405](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L405) | lemma | `rank_add` |
| [412](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L412) | lemma | `g_add` |
| [419](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L419) | theorem | `twist_rank_two` |
| [434](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L434) | theorem | `twist_rank_four` |
| [438](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L438) | theorem | `twist_matrix_rank` |
| [444](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L444) | theorem | `untwist_rms` |
| [458](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L458) | lemma | `threshold_mul` |
| [463](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L463) | lemma | `threshold_prod` |
| [472](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L472) | lemma | `threshold_g` |
| [481](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L481) | lemma | `literal_unit` |
| [489](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L489) | lemma | `literal_total` |
| [496](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L496) | theorem | `dot_weight` |
| [507](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L507) | lemma | `gate_eq` |
| [518](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L518) | theorem | `jump_score` |
| [539](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L539) | lemma | `constant_gate` |
| [545](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L545) | lemma | `homogeneous_gate` |
| [555](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L555) | theorem | `homogeneous_score` |
| [574](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L574) | theorem | `doubled_jump_witness` |
| [608](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L608) | lemma | `feature_sum` |
| [619](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L619) | lemma | `odd_margin` |
| [631](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L631) | theorem | `raw_sign` |
| [643](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L643) | lemma | `combine_even` |
| [661](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L661) | theorem | `compile_even` |
| [671](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L671) | theorem | `affine_top` |
| [677](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L677) | theorem | `depth_two_score` |
| [684](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L684) | theorem | `homogeneous_depth_two_score` |
| [694](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L694) | theorem | `depth_two_sign` |
| [700](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L700) | theorem | `homogeneous_sign` |
| [712](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L712) | theorem | `gate_count` |
| [720](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L720) | theorem | `total_gate_count` |

### Tie slices and Fourier energy

| Line | Kind | Name |
| ---: | --- | --- |
| [737](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L737) | theorem | `slice_coeff` |
| [760](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L760) | lemma | `balanced_coeff` |
| [770](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L770) | theorem | `tie_double_count` |
| [791](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L791) | theorem | `tie_slice` |
| [812](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L812) | theorem | `majority_derivative` |
| [840](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L840) | theorem | `majority_walsh` |
| [848](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L848) | theorem | `majority_even` |
| [870](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L870) | lemma | `central_identity` |
| [884](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L884) | lemma | `mass_algebra` |
| [905](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L905) | theorem | `majority_level_mass` |
| [918](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L918) | theorem | `walsh_inversion` |
| [929](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L929) | theorem | `walsh_parseval` |
| [939](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L939) | theorem | `majority_energy` |
| [954](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L954) | theorem | `qualifying_energy` |
| [973](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L973) | lemma | `coeff_le_one` |
| [979](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L979) | theorem | `qualifying_pointwise` |
| [1006](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1006) | theorem | `product_energy` |
| [1011](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1011) | theorem | `discarded_energy` |
| [1023](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1023) | theorem | `retained_bound` |

### Walsh analysis, coefficient placement and lift

| Line | Kind | Name |
| ---: | --- | --- |
| [1055](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1055) | lemma | `analysis_matrix` |
| [1064](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1064) | theorem | `analysis_rank` |
| [1068](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1068) | theorem | `analysis_rms` |
| [1081](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1081) | lemma | `analyze_synthesis` |
| [1113](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1113) | lemma | `place_at` |
| [1117](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1117) | lemma | `place_off` |
| [1120](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1120) | theorem | `place_sum` |
| [1132](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1132) | theorem | `place_norm` |
| [1137](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1137) | lemma | `place_split` |
| [1157](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1157) | theorem | `place_loads` |
| [1191](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1191) | lemma | `xor_exists` |
| [1203](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1203) | lemma | `xorMasks_chi` |
| [1210](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1210) | theorem | `lifted_character` |
| [1221](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1221) | theorem | `plain_expansion` |
| [1229](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1229) | lemma | `split_character` |
| [1242](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1242) | theorem | `lifted_analysis` |
| [1256](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1256) | theorem | `circuit_twist` |

### Bias and rank assembly

| Line | Kind | Name |
| ---: | --- | --- |
| [1269](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1269) | lemma | `dot_self` |
| [1272](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1272) | lemma | `dot_sum_nonneg` |
| [1286](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1286) | theorem | `bias_injective` |
| [1296](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1296) | theorem | `fiber_bound` |
| [1338](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1338) | theorem | `simultaneous_loads` |
| [1364](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1364) | theorem | `location_dot` |
| [1375](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1375) | theorem | `fourier_decomposition` |
| [1387](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1387) | theorem | `spectral_circuit_bound` |
| [1401](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1401) | theorem | `circuit_rank` |
| [1418](../../RhoFloor/Frontier/Round62L/Lane58WSparseFourierRank.lean#L1418) | theorem | `master_approximate_rank` |

## Exact dependency output

```text
'RhoFloor.Round62L.Lane58W.frob_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.frob_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.frob_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.frob_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.schur_load' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.opBound_load' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.column_le_opBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.entry_le_opBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.cancellation_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.frame_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.frame_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.proj_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.proj_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.proj_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.proj_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.proj_pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.spectral_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.sparse_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.column_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.spectral_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.sparse_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.sparse_rms' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.invert_capture' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.sparse_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.sign_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.g_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.chi_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.chi_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.xor_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.even_mask_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.chi_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.chi_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.walsh_orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.blocks_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.blocks_loads' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.blocks_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.blocks_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.cancellation_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.rank_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.g_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.twist_rank_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.twist_rank_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.twist_matrix_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.untwist_rms' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.threshold_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.threshold_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.threshold_g' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.literal_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.literal_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.dot_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.gate_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.jump_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.constant_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.homogeneous_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.homogeneous_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.doubled_jump_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.feature_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.odd_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.raw_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.combine_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.compile_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.affine_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.depth_two_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.homogeneous_depth_two_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.depth_two_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.homogeneous_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.gate_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.total_gate_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.slice_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.balanced_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.tie_double_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.tie_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.majority_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.majority_walsh' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.majority_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.central_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.mass_algebra' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.majority_level_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.walsh_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.walsh_parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.majority_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.qualifying_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.coeff_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.qualifying_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.product_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.discarded_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.retained_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.analysis_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.analysis_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.analysis_rms' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.analyze_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.place_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.place_off' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.place_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.place_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.place_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.place_loads' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.xor_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.xorMasks_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.lifted_character' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.plain_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.split_character' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.lifted_analysis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.circuit_twist' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.dot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.dot_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.bias_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.fiber_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.simultaneous_loads' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.location_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.fourier_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.spectral_circuit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.circuit_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane58W.master_approximate_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
```
