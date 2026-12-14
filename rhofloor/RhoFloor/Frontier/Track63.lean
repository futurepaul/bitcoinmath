module

public import RhoFloor.Frontier.Track63SwappedSumAndMacWilliamsRigidity
public import RhoFloor.Frontier.Track63FourierTruncAndNormTraceAvoid
public import RhoFloor.Frontier.Track63SuperlogCosetQuotientAvoid

@[expose] public section
namespace RhoFloor.Track63

/-- Each component theorem appears with its entire type in source order. -/
theorem track63_master_capstone :
    (type_of% @swappedSum_evenMoment_eq) ∧
    (type_of% @swappedSum_evenMoment_le) ∧
    (type_of% @evenK_jensen_signal_lb) ∧
    (type_of% @even2m_rank_moment_lb) ∧
    (type_of% @epsBiased2m_rigidity_lb) ∧
    (type_of% @dyadic_rigidity_product) ∧
    (type_of% @zeroPad_code_bias_le) ∧
    (type_of% @expanderWalk_twoStep_opNorm_le) ∧
    (type_of% @bchExpanderMatrix_isEpsBiased2m) ∧
    (type_of% @macWilliams_krawtchouk_code_duality) ∧
    (type_of% @gamma_chi2_cp_master_ceiling) ∧
    (type_of% @ballIndicator_ttStar_rank_lb) ∧
    (type_of% @fakeZeroMatrix_artifact) ∧
    (type_of% @superlog_rank_band) ∧
    (type_of% @bchExpander_rigidity_band) ∧
    (type_of% @code_sphere_packing_lower) ∧
    (type_of% @sparse_ballIndicator_ttStar) ∧
    (type_of% @sign_sq) ∧
    (type_of% @andXor_fourTerm_fourier_eq) ∧
    (type_of% @goldreich4_fourTerm_fourier_eq) ∧
    (type_of% @degreeNormalized_trace_pureRat_sound) ∧
    (type_of% @signed_flip) ∧
    (type_of% @asymmetric_rect_normTrace_exp_le) ∧
    (type_of% @kCore_peeling_edgeLoss_le) ∧
    (type_of% @greedy_bipartite_matchingColor_le) ∧
    (type_of% @fourTerm_avoids) ∧
    (type_of% @scoreCertificate) ∧
    (type_of% @scoreAverage) ∧
    (type_of% @cubeIndependent) ∧
    (type_of% @independent_restrict_sign) ∧
    (type_of% @andXor_traceTests_sound) ∧
    (type_of% @andXor_polyTime_mPow1PlusInvQ_avoid) ∧
    (type_of% @andXor_certified_exists) ∧
    (type_of% @goldreich4_pairTests_sound) ∧
    (type_of% @goldreich4_pairCore_avoid) ∧
    (type_of% @matchingBucket_square_le) ∧
    (type_of% @walshTests_force_parity) ∧
    (type_of% @parityCheck_exists) ∧
    (type_of% @parityCheck_sound) ∧
    (type_of% @all256_local3_avoid) ∧
    (type_of% @rectBlockRankCertifier_sound) ∧
    (type_of% @quotientComplement_block_allCoset_fullRank) ∧
    (type_of% @condExp_reducedHeight_block_exists) ∧
    (type_of% @mixedRigidityGen_superlog_d_quotient_avoid) ∧
    (type_of% @reducedHeight_coset_avoid) ∧
    (type_of% @pureSparse_r0_constantRate_coset_avoid) ∧
    (type_of% @cosetAvoidRankLe_iff_not_mem_bilinearRange) :=
  ⟨@swappedSum_evenMoment_eq,
   @swappedSum_evenMoment_le,
   @evenK_jensen_signal_lb,
   @even2m_rank_moment_lb,
   @epsBiased2m_rigidity_lb,
   @dyadic_rigidity_product,
   @zeroPad_code_bias_le,
   @expanderWalk_twoStep_opNorm_le,
   @bchExpanderMatrix_isEpsBiased2m,
   @macWilliams_krawtchouk_code_duality,
   @gamma_chi2_cp_master_ceiling,
   @ballIndicator_ttStar_rank_lb,
   @fakeZeroMatrix_artifact,
   @superlog_rank_band,
   @bchExpander_rigidity_band,
   @code_sphere_packing_lower,
   @sparse_ballIndicator_ttStar,
   @sign_sq,
   @andXor_fourTerm_fourier_eq,
   @goldreich4_fourTerm_fourier_eq,
   @degreeNormalized_trace_pureRat_sound,
   @signed_flip,
   @asymmetric_rect_normTrace_exp_le,
   @kCore_peeling_edgeLoss_le,
   @greedy_bipartite_matchingColor_le,
   @fourTerm_avoids,
   @scoreCertificate,
   @scoreAverage,
   @cubeIndependent,
   @independent_restrict_sign,
   @andXor_traceTests_sound,
   @andXor_polyTime_mPow1PlusInvQ_avoid,
   @andXor_certified_exists,
   @goldreich4_pairTests_sound,
   @goldreich4_pairCore_avoid,
   @matchingBucket_square_le,
   @walshTests_force_parity,
   @parityCheck_exists,
   @parityCheck_sound,
   @all256_local3_avoid,
   @rectBlockRankCertifier_sound,
   @quotientComplement_block_allCoset_fullRank,
   @condExp_reducedHeight_block_exists,
   @mixedRigidityGen_superlog_d_quotient_avoid,
   @reducedHeight_coset_avoid,
   @pureSparse_r0_constantRate_coset_avoid,
   @cosetAvoidRankLe_iff_not_mem_bilinearRange⟩

end RhoFloor.Track63
