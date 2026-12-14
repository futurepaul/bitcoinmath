# Track 63 · Lean verification record

Stage 2 on `track63/neon-leapC3-superlog-code-rigidity-and-goldreich4-avoid` uses Lean 4.36.0 on base `2cc22b547665c89ca20c21ef31050fdf034a9e54`. The unchanged Stage 1 commit is `0de3abaa2f1a62539030dcec4f28ce8f4d8ed514`. The build targets are the four modules below. The root import list and every pre-existing tracked file are unchanged.

Read the [brief](BRIEF.md) and [proof guide](PROOF_DRAFT.md) for the precise hypotheses. The rank band assumes a distance check and a signed walk representation with decay. The local-generator theorems accept a finite independent sampler. Polynomial-size BCH constructions, runtime estimates and the full low-codegree Goldreich4 asymptotic are outside the formal claims. WL63.1 and WL63.2 remain open.

## Source inventory

The 2,296 lines include 150 handwritten declarations. Of these, 86 are public, including 48 theorems, and 64 are private. The umbrella includes the other 47 theorems with their entire types. Counts use terminating newlines and the visible source declarations, including the structure declaration but excluding its generated projections.

| Module | Lines | Public | Public theorems | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | --- |
| Track63SwappedSumAndMacWilliamsRigidity | 671 | 23 | 17 | 9 | b549e4c57234b404e508e035d747da0dae08765534e47de24340501e2e36093f |
| Track63FourierTruncAndNormTraceAvoid | 1195 | 49 | 23 | 45 | 5cb925566cc6d30c00541cd2f7d2a92fa527d59cf16ac026711f0753e850c753 |
| Track63SuperlogCosetQuotientAvoid | 323 | 13 | 7 | 10 | 3b125e8819161efa30ee9ba6c58e9f0a90a50fcfe8712432369688453a2efda8 |
| Track63 | 107 | 1 | 1 | 0 | cdd1007a012fb2f3c890ed6f6e3c4515b94e1ef93d7045f0261a089f0d9f89ae |

| File or transcript | SHA-256 |
| --- | --- |
| [SKETCH.md](SKETCH.md) | d5f609e7c3c0cda0506b3260641a33b71ac70e91840335b1ae42dc51d44c2e42 |
| [WISH_PROOFS.md](WISH_PROOFS.md) | 5b158a9d1c7cb37c1ef84684bc4afdda0755ac89b4f7edceee8d69bce22b358c |
| [probe_track63.py](probe_track63.py) | 99d8b37f9f1dadd56cbae48411075c292c182cd6b7c019ab6d4fb2d200400f1b |
| [verify_track63.py](verify_track63.py) | 3599a7c69849fbc18f147b257841a1a4357c12b831b64a3085ea8612d6edfe4f |
| [BRIEF.md](BRIEF.md) | a83bc244208d7548630fc6b87dde70d5a9d92da21aeb017ec0e2ce9c3bfa3f9b |
| [PROOF_DRAFT.md](PROOF_DRAFT.md) | 565dc12d164f2bf0ed28e95de14a793eaa2e7569a59e8fb9cee968aedc0e9f09 |
| Audit | 8d024184d92bd250a08de4330bab04c6b64d8b8f965964a7a451fc5915763c42 |
| Full audit | 8a23c5eddf9772156f467677811e04f820d94282f1cf8472351af5be7126755a |
| Verifier | abe196058413a689e747d93675bb8502bf2f340580af091bd18158e878f563a9 |

## Reproduction

In this directory run the independent standard-library verifier. The second invocation repeats the Lean builds and checks. Both compare the complete Python output to the Verifier block below.

```bash
taskset -c 6 python3 -W error -B verify_track63.py
taskset -c 6 python3 -W error -B verify_track63.py --replay
```

The replay prefixes every Lean and Lake process with the following command.

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1
```

It builds all four modules and recompiles each into a temporary directory with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`. The generated Lean driver audits the 86 public source names and the 41 additional constants under the imported namespace. It checks each component type with `Lean.Meta.isDefEq` against the corresponding conjunct, including the final type. The separate repository audit reads the complete modules with private bodies. The 127 namespace declarations and 306 full declarations are overlapping populations. Each audit below preserves stdout verbatim, excluding systemd's variable invocation identifiers on stderr.

The default run hashes the sources and transcripts, validates all declaration links and the umbrella order, and checks top-level helper use with Python's AST. The finite controls include corrupted complement columns, an in-range target, correlated signs, a failed signal inequality and a sparse ball family with ratio below one. Small exhaustive shift checks in Python serve as independent tests. The quotient construction itself uses the projected column span.

## Declaration index

### Track63SwappedSumAndMacWilliamsRigidity

| Source | Kind | Visibility |
| --- | --- | --- |
| [Binary](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L14) | abbrev | public |
| [mean](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L16) | def | public |
| [swap](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L18) | theorem | private |
| [tensor](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L23) | theorem | private |
| [squareMean](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L29) | theorem | private |
| [IsEpsBiased2m](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L35) | def | public |
| [corr](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L39) | def | public |
| [moment](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L42) | def | public |
| [probeTensor](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L45) | theorem | private |
| [swappedSum_evenMoment_eq](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L52) | theorem | public |
| [pairCount](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L60) | theorem | private |
| [wt_tuple](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L103) | theorem | private |
| [swappedSum_evenMoment_le](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L111) | theorem | public |
| [evenK_jensen_signal_lb](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L145) | theorem | public |
| [fiberCS](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L181) | theorem | private |
| [even2m_rank_moment_lb](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L213) | theorem | public |
| [epsBiased2m_rigidity_lb](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L250) | theorem | public |
| [dyadic_rigidity_product](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L271) | theorem | public |
| [zeroPad_code_bias_le](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L330) | theorem | public |
| [expanderWalk_twoStep_opNorm_le](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L344) | theorem | public |
| [bchExpanderMatrix_isEpsBiased2m](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L367) | theorem | public |
| [orthogonal](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L384) | theorem | private |
| [macWilliams_krawtchouk_code_duality](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L404) | theorem | public |
| [gamma_chi2_cp_master_ceiling](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L428) | theorem | public |
| [ballCS](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L465) | theorem | private |
| [ballIndicator_ttStar_rank_lb](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L498) | theorem | public |
| [fakeZeroMatrix_artifact](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L522) | theorem | public |
| [superlog_rank_band](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L540) | theorem | public |
| [bchExpander_rigidity_band](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L604) | theorem | public |
| [code_sphere_packing_lower](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L629) | theorem | public |
| [syndromeBall](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L648) | def | public |
| [sparse_ballIndicator_ttStar](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L651) | theorem | public |

### Track63FourierTruncAndNormTraceAvoid

| Source | Kind | Visibility |
| --- | --- | --- |
| [sign](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L19) | def | public |
| [sign_sq](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L21) | theorem | public |
| [sign_xor](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L23) | theorem | private |
| [sign_and](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L26) | theorem | private |
| [andXor_fourTerm_fourier_eq](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L30) | theorem | public |
| [goldreich4_fourTerm_fourier_eq](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L37) | theorem | public |
| [diagInv](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L46) | def | public |
| [mass](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L47) | def | private |
| [cancelDiag](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L49) | theorem | private |
| [Good](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L57) | def | private |
| [goodMass](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L60) | theorem | private |
| [goodCongr](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L66) | theorem | private |
| [goodCS](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L74) | theorem | private |
| [powerGood](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L87) | theorem | private |
| [logConvex](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L101) | theorem | private |
| [grow](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L114) | theorem | private |
| [massEval](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L136) | theorem | private |
| [traceBound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L141) | theorem | private |
| [growthBound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L172) | theorem | private |
| [normalizedGram](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L187) | theorem | private |
| [degreeNormalized_trace_pureRat_sound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L198) | theorem | public |
| [evenParts](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L238) | def | public |
| [pairings](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L243) | def | private |
| [pairs_le](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L247) | theorem | private |
| [average](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L256) | def | public |
| [IndependentSigns](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L258) | def | public |
| [degree](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L262) | def | public |
| [signed](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L264) | def | public |
| [signed_flip](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L268) | theorem | public |
| [stepEval](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L274) | theorem | private |
| [budget](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L283) | def | private |
| [budget_step](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L285) | theorem | private |
| [nextBound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L302) | theorem | private |
| [walkBound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L343) | theorem | private |
| [leftTrace](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L370) | theorem | private |
| [flipTrace](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L395) | theorem | private |
| [asymmetric_rect_normTrace_exp_le](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L400) | theorem | public |
| [Core](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L422) | def | public |
| [live](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L425) | def | private |
| [peel](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L429) | theorem | private |
| [kCore_peeling_edgeLoss_le](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L459) | theorem | public |
| [greedy_bipartite_matchingColor_le](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L471) | theorem | public |
| [fourTerm_avoids](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L517) | theorem | public |
| [sumDeg](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L529) | theorem | private |
| [signedForm](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L532) | theorem | private |
| [score](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L543) | def | public |
| [SmallForm](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L550) | def | public |
| [activeDegree](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L555) | theorem | private |
| [activePos](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L562) | theorem | private |
| [scoreBound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L566) | theorem | private |
| [scoreCertificate](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L579) | theorem | public |
| [scoreAverage](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L596) | theorem | public |
| [cubeIndependent](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L611) | theorem | public |
| [independent_restrict_sign](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L636) | theorem | public |
| [markovThree](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L646) | theorem | private |
| [AndXorGen](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L664) | structure | public |
| [AndXorGen.eval](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L670) | def | public |
| [AndXorGen.Avoids](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L673) | def | public |
| [AndXorGen.target](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L675) | def | public |
| [masked](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L677) | def | public |
| [TraceTests](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L681) | def | public |
| [coreDegree](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L689) | theorem | private |
| [selectTests](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L702) | theorem | private |
| [gateLower](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L731) | theorem | private |
| [andXor_traceTests_sound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L742) | theorem | public |
| [andXor_polyTime_mPow1PlusInvQ_avoid](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L765) | theorem | public |
| [andXor_certified_exists](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L789) | theorem | public |
| [goldreich4](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L801) | def | public |
| [pairVertex](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L806) | def | public |
| [PairTests](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L809) | def | public |
| [goldreich4_pairTests_sound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L817) | theorem | public |
| [signedMask](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L848) | theorem | private |
| [goldreich4_pairCore_avoid](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L859) | theorem | public |
| [matchingBucket_square_le](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L888) | theorem | public |
| [Triple](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L922) | abbrev | public |
| [paritySign](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L924) | def | public |
| [IsParity](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L925) | def | public |
| [readTriple](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L928) | def | public |
| [phase_sq](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L931) | theorem | private |
| [deltaBit](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L934) | theorem | private |
| [deltaTriple](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L937) | theorem | private |
| [tight](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L944) | theorem | private |
| [WalshTests](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L958) | def | public |
| [seven](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L962) | theorem | private |
| [histogram](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L976) | theorem | private |
| [walshTests_force_parity](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1020) | theorem | public |
| [walshSelect](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1047) | theorem | private |
| [atom](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1069) | def | private |
| [parityProducts](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1073) | theorem | private |
| [ParityCheck](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1107) | def | public |
| [parityCheck_exists](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1114) | theorem | public |
| [parityCheck_sound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1132) | theorem | public |
| [local3](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1146) | def | public |
| [all256_local3_avoid](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1151) | theorem | public |

### Track63SuperlogCosetQuotientAvoid

| Source | Kind | Visibility |
| --- | --- | --- |
| [F](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L14) | abbrev | public |
| [Rect](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L15) | abbrev | public |
| [Flat](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L16) | abbrev | public |
| [unvec](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L18) | def | public |
| [charge](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L23) | theorem | private |
| [rectBlockRankCertifier_sound](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L39) | theorem | public |
| [full](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L59) | theorem | private |
| [quotientComplement_block_allCoset_fullRank](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L67) | theorem | public |
| [packing](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L104) | theorem | private |
| [tile](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L109) | theorem | private |
| [atVector](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L139) | def | private |
| [atVector_surj](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L144) | theorem | private |
| [badMap](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L152) | def | private |
| [badSize](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L155) | theorem | private |
| [condExp_reducedHeight_block_exists](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L184) | theorem | public |
| [project](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L216) | def | private |
| [flatten](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L222) | def | public |
| [MixedWitness](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L224) | def | public |
| [witness](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L230) | theorem | private |
| [mixedRigidityGen_superlog_d_quotient_avoid](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L248) | theorem | public |
| [reducedHeight_coset_avoid](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L257) | theorem | public |
| [pureSparse_r0_constantRate_coset_avoid](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L265) | theorem | public |
| [cosetAvoidRankLe_iff_not_mem_bilinearRange](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L305) | theorem | public |

### Track63

| Source | Kind | Visibility |
| --- | --- | --- |
| [track63_master_capstone](../../../RhoFloor/Frontier/Track63.lean#L11) | theorem | public |

## Audit

```text
'RhoFloor.Track63.Binary' does not depend on any axioms
'RhoFloor.Track63.mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.IsEpsBiased2m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.corr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.swappedSum_evenMoment_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.swappedSum_evenMoment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.evenK_jensen_signal_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.even2m_rank_moment_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.epsBiased2m_rigidity_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.dyadic_rigidity_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.zeroPad_code_bias_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.expanderWalk_twoStep_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.bchExpanderMatrix_isEpsBiased2m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.macWilliams_krawtchouk_code_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.gamma_chi2_cp_master_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.ballIndicator_ttStar_rank_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.fakeZeroMatrix_artifact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.superlog_rank_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.bchExpander_rigidity_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.code_sphere_packing_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.syndromeBall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.sparse_ballIndicator_ttStar' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.sign' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track63.sign_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.andXor_fourTerm_fourier_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.goldreich4_fourTerm_fourier_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.diagInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.degreeNormalized_trace_pureRat_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.evenParts' does not depend on any axioms
'RhoFloor.Track63.average' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.IndependentSigns' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.signed_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.asymmetric_rect_normTrace_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.Core' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.kCore_peeling_edgeLoss_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.greedy_bipartite_matchingColor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.fourTerm_avoids' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.score' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.SmallForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.scoreCertificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.scoreAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.cubeIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.independent_restrict_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.AndXorGen' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.eval' depends on axioms: [propext]
'RhoFloor.Track63.AndXorGen.Avoids' depends on axioms: [propext]
'RhoFloor.Track63.AndXorGen.target' does not depend on any axioms
'RhoFloor.Track63.masked' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.TraceTests' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.andXor_traceTests_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.andXor_polyTime_mPow1PlusInvQ_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.andXor_certified_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.goldreich4' depends on axioms: [propext]
'RhoFloor.Track63.pairVertex' depends on axioms: [propext]
'RhoFloor.Track63.PairTests' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.goldreich4_pairTests_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.goldreich4_pairCore_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.matchingBucket_square_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.Triple' does not depend on any axioms
'RhoFloor.Track63.paritySign' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.IsParity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.readTriple' depends on axioms: [propext]
'RhoFloor.Track63.WalshTests' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.walshTests_force_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.ParityCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.parityCheck_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.parityCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.local3' depends on axioms: [propext]
'RhoFloor.Track63.all256_local3_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.F' does not depend on any axioms
'RhoFloor.Track63.Rect' does not depend on any axioms
'RhoFloor.Track63.Flat' does not depend on any axioms
'RhoFloor.Track63.unvec' depends on axioms: [Quot.sound]
'RhoFloor.Track63.rectBlockRankCertifier_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.quotientComplement_block_allCoset_fullRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.condExp_reducedHeight_block_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.flatten' does not depend on any axioms
'RhoFloor.Track63.MixedWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.mixedRigidityGen_superlog_d_quotient_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.reducedHeight_coset_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.pureSparse_r0_constantRate_coset_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.cosetAvoidRankLe_iff_not_mem_bilinearRange' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.track63_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.degree.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.signed.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.AndXorGen.noConfusionType' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.mk' does not depend on any axioms
'RhoFloor.Track63.AndXorGen._sizeOf_inst' does not depend on any axioms
'RhoFloor.Track63.average.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.diagInv.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.AndXorGen.γ' does not depend on any axioms
'RhoFloor.Track63.diagInv.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.evenParts._f' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.β' does not depend on any axioms
'RhoFloor.Track63.syndromeBall._proof_1' depends on axioms: [propext]
'RhoFloor.Track63.evenParts.eq_2' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.v' does not depend on any axioms
'RhoFloor.Track63.goldreich4.eq_1' depends on axioms: [propext]
'RhoFloor.Track63.readTriple.eq_1' depends on axioms: [propext]
'RhoFloor.Track63.evenParts.eq_1' does not depend on any axioms
'RhoFloor.Track63.evenParts._unsafe_rec' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Track63.AndXorGen._sizeOf_1' does not depend on any axioms
'RhoFloor.Track63.signed.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.evenParts._sunfold' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.mk.inj' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.eval._proof_1' depends on axioms: [propext]
'RhoFloor.Track63.sign.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track63.AndXorGen.noConfusion' does not depend on any axioms
'RhoFloor.Track63.paritySign.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.AndXorGen.recOn' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.casesOn' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.target.eq_1' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.α' does not depend on any axioms
'RhoFloor.Track63.degree.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.AndXorGen.mk.injEq' depends on axioms: [propext]
'RhoFloor.Track63.AndXorGen.mk.noConfusion' does not depend on any axioms
'RhoFloor.Track63.mean.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.AndXorGen.ctorIdx' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.rec' does not depend on any axioms
'RhoFloor.Track63.AndXorGen.mk._flat_ctor' does not depend on any axioms
'RhoFloor.Track63.score.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.masked.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track63.evenParts.match_1' does not depend on any axioms
isDefEq passed for 47 complete component theorem types.
```

## Full audit

```text
RhoFloor.Frontier.Track63SwappedSumAndMacWilliamsRigidity: 87 decls checked, bad=0
RhoFloor.Frontier.Track63FourierTruncAndNormTraceAvoid: 178 decls checked, bad=0
RhoFloor.Frontier.Track63SuperlogCosetQuotientAvoid: 40 decls checked, bad=0
RhoFloor.Frontier.Track63: 1 decls checked, bad=0
TOTAL: 4 modules, 306 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Verifier

```text
Track 63  150 source declarations, 86 public, 47 conjuncts
A1  6 spheres, 510 ceiling tests, ball ratios 1250/777 and 1250/5531, fake rank on I8
A2  exact swapped moments 2,4, epsilon 1/4, R(1)=102, 12 rank budgets
B1  384 signed rectangular traces, 12288 form tests, biased sampler rejected
B1/B2  256 Walsh tables, 254 trace rejections, 2 parity checks, orbit 24, 1940 BCH checks, 63 peeled, two 3072-edge certificates
B2  1 heavy buckets, 10 matchings, C4 high-degree mass 163/16
B3a  9 blocks x 32 shifts, 32 joint-span certificates at d=20, corrupt column rejected
B3b-d  27 conditional bits, 224 evaluations, sparse distance 2, 240/512 avoid bilinear image
PASS  provenance, Lean hashes, declaration anchors, audit pins and independent controls
```
