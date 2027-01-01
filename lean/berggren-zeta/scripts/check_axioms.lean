import BerggrenZeta

-- Main closed-form theorem
#print axioms BerggrenZeta.berggren_closed_form
#print axioms BerggrenZeta.Zarith_closed_form

-- Round 25: D4 boundary partition / exact boundary correction
#print axioms BerggrenZeta.primSet_card_eq_sum_parts
#print axioms BerggrenZeta.interiorOppPart_card
#print axioms BerggrenZeta.oddOddInteriorPart_card
#print axioms BerggrenZeta.boundary_partition_counts
#print axioms BerggrenZeta.boundary_partition_coeff
#print axioms BerggrenZeta.boundary_partition_formal_dirichlet

-- Round 25: Perron pole leakage algebraic kernel
#print axioms BerggrenZeta.perron_pole_leakage
#print axioms BerggrenZeta.perron_kernel_abs_le
#print axioms BerggrenZeta.perron_pole_leakage_bound


-- Round 26: parabolic submonoid height summability and D=5 finite-group model
#print axioms BerggrenZeta.Parabolic.parabolic_height_summable
#print axioms BerggrenZeta.Parabolic.parabolic_height_summable_49_50
#print axioms BerggrenZeta.Parabolic.height_rpow_le_codeWeight
#print axioms BerggrenZeta.Parabolic.codeWeight_summable
#print axioms BerggrenZeta.Parabolic.head_bounds
#print axioms BerggrenZeta.Parabolic.tsum_wA_le
#print axioms BerggrenZeta.Parabolic.tsum_wC_le
#print axioms BerggrenZeta.TwinForestD5.classDifference_eq_weighted_char
#print axioms BerggrenZeta.TwinForestD5.local_factor_identity

-- Round 27: D=-23 coefficient/class-character model
#print axioms BerggrenZeta.CubicForestD23.Q2_eq_Q3_neg_y
#print axioms BerggrenZeta.CubicForestD23.repCount_Q2_eq_Q3
#print axioms BerggrenZeta.CubicForestD23.primRepCount_Q2_eq_Q3
#print axioms BerggrenZeta.CubicForestD23.formalZ_Q2_eq_Q3
#print axioms BerggrenZeta.CubicForestD23.signedCoeff_eq_two_lCoeff
#print axioms BerggrenZeta.CubicForestD23.characterCombination_eq_signed
#print axioms BerggrenZeta.CubicForestD23.chi3_sum_zero
#print axioms BerggrenZeta.CubicForestD23.chi3_sq_sum_zero
#print axioms BerggrenZeta.CubicForestD23.classCharacterCoeff_eq_lCoeff
#print axioms BerggrenZeta.CubicForestD23.signedCoeff_eq_two_classCharacter
#print axioms BerggrenZeta.CubicForestD23.primSigned_eq_two_primClassCharacter


-- Round 28: D=-47 coefficient/class-character model
#print axioms BerggrenZeta.DihedralForestD47.Q2p_eq_Q2m_neg_y
#print axioms BerggrenZeta.DihedralForestD47.Q3p_eq_Q3m_neg_y
#print axioms BerggrenZeta.DihedralForestD47.repCount_Q2p_eq_Q2m
#print axioms BerggrenZeta.DihedralForestD47.repCount_Q3p_eq_Q3m
#print axioms BerggrenZeta.DihedralForestD47.primRepCount_Q2p_eq_Q2m
#print axioms BerggrenZeta.DihedralForestD47.formalZ_Q2p_eq_Q2m
#print axioms BerggrenZeta.DihedralForestD47.phi_pole_residue_cancellation
#print axioms BerggrenZeta.DihedralForestD47.goldenConj_eq_one_sub_goldenRatio
#print axioms BerggrenZeta.DihedralForestD47.goldenRatio_quadratic
#print axioms BerggrenZeta.DihedralForestD47.weight_sum_zero_at_phi
#print axioms BerggrenZeta.DihedralForestD47.L1Combination_diagonal_zero
#print axioms BerggrenZeta.DihedralForestD47.chi5_sum_zero
#print axioms BerggrenZeta.DihedralForestD47.chi5_sq_sum_zero
#print axioms BerggrenZeta.DihedralForestD47.pair_sum_quadratic
#print axioms BerggrenZeta.DihedralForestD47.symmetric_coefficients_sum_zero
#print axioms BerggrenZeta.DihedralForestD47.symmetricCharacterCombination_diagonal_zero

-- Round 28: E8 degree-8 zonal harmonic and root-shell evaluation
#print axioms BerggrenZeta.E8HarmonicDelta.zonal8_eq_C8
#print axioms BerggrenZeta.E8HarmonicDelta.zonal8_harmonic
#print axioms BerggrenZeta.E8HarmonicDelta.P8RootSum_eq_144
#print axioms BerggrenZeta.E8HarmonicDelta.e8_root_shell_P8_ne_zero
#print axioms BerggrenZeta.E8HarmonicDelta.P8ZonalShell_eq_103680

-- Round 29: induced jump maps of A and C
#print axioms BerggrenZeta.InducedJumpMap.NA_sq
#print axioms BerggrenZeta.InducedJumpMap.NC_sq
#print axioms BerggrenZeta.InducedJumpMap.MA_pow
#print axioms BerggrenZeta.InducedJumpMap.MC_pow
#print axioms BerggrenZeta.InducedJumpMap.MA_pow_explicit
#print axioms BerggrenZeta.InducedJumpMap.MC_pow_explicit
#print axioms BerggrenZeta.InducedJumpMap.MA_pow_modEq
#print axioms BerggrenZeta.InducedJumpMap.MC_pow_modEq
#print axioms BerggrenZeta.InducedJumpMap.hasDerivAt_gA
#print axioms BerggrenZeta.InducedJumpMap.hasDerivAt_gC
#print axioms BerggrenZeta.InducedJumpMap.deriv_gA_Icc
#print axioms BerggrenZeta.InducedJumpMap.deriv_gC_Icc
#print axioms BerggrenZeta.InducedJumpMap.deriv_gA_le
#print axioms BerggrenZeta.InducedJumpMap.deriv_gC_le
#print axioms BerggrenZeta.InducedJumpMap.gA_mem_Icc
#print axioms BerggrenZeta.InducedJumpMap.gC_mem_Icc
#print axioms BerggrenZeta.InducedJumpMap.deriv_gA_one_sharp
#print axioms BerggrenZeta.InducedJumpMap.deriv_gC_one_sharp

-- Round 29: general-k E8 zonal harmonic tower and degree-12 shell witness
#print axioms BerggrenZeta.E8HarmonicTower.c_recurrence
#print axioms BerggrenZeta.E8HarmonicTower.c_recurrence_directive
#print axioms BerggrenZeta.E8HarmonicTower.eval_Zpoly
#print axioms BerggrenZeta.E8HarmonicTower.laplacianPoly_Zpoly
#print axioms BerggrenZeta.E8HarmonicTower.eval_laplacianPoly_Zpoly
#print axioms BerggrenZeta.E8HarmonicTower.C12_eq_sum
#print axioms BerggrenZeta.E8HarmonicTower.E8RootShell_grouped_counts
#print axioms BerggrenZeta.E8HarmonicTower.shellSum12_eq
#print axioms BerggrenZeta.E8HarmonicTower.e8_shell_P12_ne_zero

-- Round 30: D=-71 finite dihedral class-character model
#print axioms BerggrenZeta.DihedralForestD71.Q2p_eq_Q2m_neg_y
#print axioms BerggrenZeta.DihedralForestD71.Q3p_eq_Q3m_neg_y
#print axioms BerggrenZeta.DihedralForestD71.Q4p_eq_Q4m_neg_y
#print axioms BerggrenZeta.DihedralForestD71.repCount_Q2p_eq_Q2m
#print axioms BerggrenZeta.DihedralForestD71.repCount_Q3p_eq_Q3m
#print axioms BerggrenZeta.DihedralForestD71.repCount_Q4p_eq_Q4m
#print axioms BerggrenZeta.DihedralForestD71.primRepCount_Q2p_eq_Q2m
#print axioms BerggrenZeta.DihedralForestD71.primRepCount_Q3p_eq_Q3m
#print axioms BerggrenZeta.DihedralForestD71.primRepCount_Q4p_eq_Q4m
#print axioms BerggrenZeta.DihedralForestD71.formalZ_Q2p_eq_Q2m
#print axioms BerggrenZeta.DihedralForestD71.formalZ_Q3p_eq_Q3m
#print axioms BerggrenZeta.DihedralForestD71.formalZ_Q4p_eq_Q4m
#print axioms BerggrenZeta.DihedralForestD71.primFormalZ_Q2p_eq_Q2m
#print axioms BerggrenZeta.DihedralForestD71.primFormalZ_Q3p_eq_Q3m
#print axioms BerggrenZeta.DihedralForestD71.primFormalZ_Q4p_eq_Q4m
#print axioms BerggrenZeta.DihedralForestD71.zeta7_isPrimitiveRoot
#print axioms BerggrenZeta.DihedralForestD71.zeta7_pow_sum_zero
#print axioms BerggrenZeta.DihedralForestD71.cos_sum_zero
#print axioms BerggrenZeta.DihedralForestD71.heptagonal_cancellation_general
#print axioms BerggrenZeta.DihedralForestD71.heptagonal_cancellation_1
#print axioms BerggrenZeta.DihedralForestD71.heptagonal_cancellation_2
#print axioms BerggrenZeta.DihedralForestD71.heptagonal_cancellation_3
#print axioms BerggrenZeta.DihedralForestD71.heptagonal_cancellation_all
#print axioms BerggrenZeta.DihedralForestD71.heptagonalCombination_diagonal_zero
#print axioms BerggrenZeta.DihedralForestD71.seventh_root_pow_seven
#print axioms BerggrenZeta.DihedralForestD71.chi7_sum_zero
#print axioms BerggrenZeta.DihedralForestD71.chi7_sq_sum_zero
#print axioms BerggrenZeta.DihedralForestD71.chi7_pow_seven
#print axioms BerggrenZeta.DihedralForestD71.symmetricCharacterCombination_diagonal_zero

-- Round 31 Track 2: quaternion norm forms Q0, Q1 for B_{11,infty}
#print axioms BerggrenZeta.QuaternionX011.four_mul_Q0
#print axioms BerggrenZeta.QuaternionX011.eight_mul_Q1
#print axioms BerggrenZeta.QuaternionX011.Q0_eq_zero_iff
#print axioms BerggrenZeta.QuaternionX011.Q1_eq_zero_iff
#print axioms BerggrenZeta.QuaternionX011.Q0R_pos
#print axioms BerggrenZeta.QuaternionX011.Q1R_pos
#print axioms BerggrenZeta.QuaternionX011.Q0_pos_of_ne_zero
#print axioms BerggrenZeta.QuaternionX011.Q1_pos_of_ne_zero
#print axioms BerggrenZeta.QuaternionX011.eleven_mul_Q1_le
#print axioms BerggrenZeta.QuaternionX011.Q0_coord_bounds_of_le_four
#print axioms BerggrenZeta.QuaternionX011.Q1_coord_bounds_of_le_four
#print axioms BerggrenZeta.QuaternionX011.repCount_Q0_1
#print axioms BerggrenZeta.QuaternionX011.repCount_Q0_2
#print axioms BerggrenZeta.QuaternionX011.repCount_Q0_3
#print axioms BerggrenZeta.QuaternionX011.repCount_Q0_4
#print axioms BerggrenZeta.QuaternionX011.repCount_Q1_1
#print axioms BerggrenZeta.QuaternionX011.repCount_Q1_2
#print axioms BerggrenZeta.QuaternionX011.repCount_Q1_3
#print axioms BerggrenZeta.QuaternionX011.repCount_Q1_4
#print axioms BerggrenZeta.QuaternionX011.thetaDiff_values
#print axioms BerggrenZeta.QuaternionX011.normalizedDiff_values
#print axioms BerggrenZeta.QuaternionX011.normalizedDiff_eq_f11Leading
#print axioms BerggrenZeta.QuaternionX011.common_eisenstein_cancellation
#print axioms BerggrenZeta.QuaternionX011.classChar2_sum_zero
#print axioms BerggrenZeta.QuaternionX011.classResidue_zero
#print axioms BerggrenZeta.QuaternionX011.shared_pole_residue_cancellation

-- Round 32 Track 2: level-14 Eichler-order norm forms Q14_0, Q14_1
#print axioms BerggrenZeta.QuaternionX014.twelve_mul_Q0
#print axioms BerggrenZeta.QuaternionX014.twelve_mul_Q1
#print axioms BerggrenZeta.QuaternionX014.Q0_eq_zero_iff
#print axioms BerggrenZeta.QuaternionX014.Q1_eq_zero_iff
#print axioms BerggrenZeta.QuaternionX014.Q0R_pos
#print axioms BerggrenZeta.QuaternionX014.Q1R_pos
#print axioms BerggrenZeta.QuaternionX014.Q0_pos_of_ne_zero
#print axioms BerggrenZeta.QuaternionX014.Q1_pos_of_ne_zero
#print axioms BerggrenZeta.QuaternionX014.seven_mul_x1_sq_le_twelve_mul_Q0
#print axioms BerggrenZeta.QuaternionX014.seven_mul_x1_sq_le_six_mul_Q1
#print axioms BerggrenZeta.QuaternionX014.Q0_coord_bounds_of_le_four
#print axioms BerggrenZeta.QuaternionX014.Q1_coord_bounds_of_le_four
#print axioms BerggrenZeta.QuaternionX014.repCount_Q0_1
#print axioms BerggrenZeta.QuaternionX014.repCount_Q0_2
#print axioms BerggrenZeta.QuaternionX014.repCount_Q0_3
#print axioms BerggrenZeta.QuaternionX014.repCount_Q0_4
#print axioms BerggrenZeta.QuaternionX014.repCount_Q1_1
#print axioms BerggrenZeta.QuaternionX014.repCount_Q1_2
#print axioms BerggrenZeta.QuaternionX014.repCount_Q1_3
#print axioms BerggrenZeta.QuaternionX014.repCount_Q1_4
#print axioms BerggrenZeta.QuaternionX014.thetaDiff_values
#print axioms BerggrenZeta.QuaternionX014.thetaDiff_eq_six_mul_f14Leading
#print axioms BerggrenZeta.QuaternionX014.normalizedDiff_values
#print axioms BerggrenZeta.QuaternionX014.normalizedDiff_eq_f14Leading
#print axioms BerggrenZeta.QuaternionX014.common_eisenstein_cancellation
#print axioms BerggrenZeta.QuaternionX014.classChar2_sum_zero
#print axioms BerggrenZeta.QuaternionX014.classResidue_zero
#print axioms BerggrenZeta.QuaternionX014.shared_pole_residue_cancellation

-- Round 32 Track 2: symplectic GKP Hermite ladder and lattice certificates
#print axioms BerggrenZeta.SymplecticHermiteLadder.one_lt_two_div_sqrt_three
#print axioms BerggrenZeta.SymplecticHermiteLadder.two_div_sqrt_three_lt_sqrt_two
#print axioms BerggrenZeta.SymplecticHermiteLadder.sqrt_two_lt_two
#print axioms BerggrenZeta.SymplecticHermiteLadder.hermite_ladder_inequalities
#print axioms BerggrenZeta.SymplecticHermiteLadder.det_gramZ2
#print axioms BerggrenZeta.SymplecticHermiteLadder.det_gramA2
#print axioms BerggrenZeta.SymplecticHermiteLadder.det_gramD4
#print axioms BerggrenZeta.SymplecticHermiteLadder.normSq_A2
#print axioms BerggrenZeta.SymplecticHermiteLadder.normSq_D4
#print axioms BerggrenZeta.SymplecticHermiteLadder.normSq_E8
#print axioms BerggrenZeta.SymplecticHermiteLadder.twelve_mul_normSq_D4
#print axioms BerggrenZeta.SymplecticHermiteLadder.four_mul_normSq_E8
#print axioms BerggrenZeta.SymplecticHermiteLadder.Z2_minNormSq
#print axioms BerggrenZeta.SymplecticHermiteLadder.A2_minNormSq
#print axioms BerggrenZeta.SymplecticHermiteLadder.D4_minNormSq
#print axioms BerggrenZeta.SymplecticHermiteLadder.E8_minNormSq
#print axioms BerggrenZeta.SymplecticHermiteLadder.z2_hermite
#print axioms BerggrenZeta.SymplecticHermiteLadder.a2_hermite
#print axioms BerggrenZeta.SymplecticHermiteLadder.d4_hermite
#print axioms BerggrenZeta.SymplecticHermiteLadder.e8_hermite
#print axioms BerggrenZeta.SymplecticHermiteLadder.leech_hermite
#print axioms BerggrenZeta.SymplecticHermiteLadder.hermite_ladder_values
#print axioms BerggrenZeta.SymplecticHermiteLadder.hermite_ladder_strict
#print axioms BerggrenZeta.SymplecticHermiteLadder.z2_covolume
#print axioms BerggrenZeta.SymplecticHermiteLadder.a2_covolume
#print axioms BerggrenZeta.SymplecticHermiteLadder.d4_covolume
#print axioms BerggrenZeta.SymplecticHermiteLadder.e8_covolume
#print axioms BerggrenZeta.SymplecticHermiteLadder.leech_covolume
#print axioms BerggrenZeta.SymplecticHermiteLadder.z2Data_certified
#print axioms BerggrenZeta.SymplecticHermiteLadder.a2Data_certified
#print axioms BerggrenZeta.SymplecticHermiteLadder.d4Data_certified
#print axioms BerggrenZeta.SymplecticHermiteLadder.e8Data_certified
#print axioms BerggrenZeta.SymplecticHermiteLadder.leechData_certified

-- Round 33 Track 2: level-15 Eichler-order norm forms Q15_0, Q15_1
#print axioms BerggrenZeta.QuaternionX015.four_mul_Q0
#print axioms BerggrenZeta.QuaternionX015.eight_mul_Q1
#print axioms BerggrenZeta.QuaternionX015.Q0_eq_zero_iff
#print axioms BerggrenZeta.QuaternionX015.Q1_eq_zero_iff
#print axioms BerggrenZeta.QuaternionX015.Q0R_pos
#print axioms BerggrenZeta.QuaternionX015.Q1R_pos
#print axioms BerggrenZeta.QuaternionX015.Q0_pos_of_ne_zero
#print axioms BerggrenZeta.QuaternionX015.Q1_pos_of_ne_zero
#print axioms BerggrenZeta.QuaternionX015.repCount_Q0_1
#print axioms BerggrenZeta.QuaternionX015.repCount_Q0_2
#print axioms BerggrenZeta.QuaternionX015.repCount_Q0_3
#print axioms BerggrenZeta.QuaternionX015.repCount_Q0_4
#print axioms BerggrenZeta.QuaternionX015.repCount_Q1_1
#print axioms BerggrenZeta.QuaternionX015.repCount_Q1_2
#print axioms BerggrenZeta.QuaternionX015.repCount_Q1_3
#print axioms BerggrenZeta.QuaternionX015.repCount_Q1_4
#print axioms BerggrenZeta.QuaternionX015.thetaDiff_values
#print axioms BerggrenZeta.QuaternionX015.thetaDiff_eq_four_mul_f15Leading
#print axioms BerggrenZeta.QuaternionX015.normalizedDiff_values
#print axioms BerggrenZeta.QuaternionX015.normalizedDiff_eq_f15Leading
#print axioms BerggrenZeta.QuaternionX015.common_eisenstein_cancellation
#print axioms BerggrenZeta.QuaternionX015.classChar2_sum_zero
#print axioms BerggrenZeta.QuaternionX015.classResidue_zero
#print axioms BerggrenZeta.QuaternionX015.shared_pole_residue_cancellation

-- Round 33 Track 2: norm bounds and reduction inequalities for quaternary forms
#print axioms BerggrenZeta.QuaternionNormBounds.cauchy_schwarz_sq
#print axioms BerggrenZeta.QuaternionNormBounds.normSq_eq_qform
#print axioms BerggrenZeta.QuaternionNormBounds.bilin_swap
#print axioms BerggrenZeta.QuaternionNormBounds.qform_add
#print axioms BerggrenZeta.QuaternionNormBounds.qform_sub
#print axioms BerggrenZeta.QuaternionNormBounds.reduction_step_le
#print axioms BerggrenZeta.QuaternionNormBounds.qform_subScaled
#print axioms BerggrenZeta.QuaternionNormBounds.reduction_step_mul_le
#print axioms BerggrenZeta.QuaternionNormBounds.gramD4_symmetric
#print axioms BerggrenZeta.QuaternionNormBounds.gramD4_reduction_step
#print axioms BerggrenZeta.QuaternionNormBounds.gram4Q0_symmetric
#print axioms BerggrenZeta.QuaternionNormBounds.gram8Q1_symmetric
#print axioms BerggrenZeta.QuaternionNormBounds.qform_gram4Q0
#print axioms BerggrenZeta.QuaternionNormBounds.qform_gram8Q1
#print axioms BerggrenZeta.QuaternionNormBounds.qform_gram4Q0_nonneg
#print axioms BerggrenZeta.QuaternionNormBounds.qform_gram8Q1_nonneg
#print axioms BerggrenZeta.QuaternionNormBounds.gram4Q0_reduction_step
#print axioms BerggrenZeta.QuaternionNormBounds.gram8Q1_reduction_step
#print axioms BerggrenZeta.QuaternionNormBounds.Q15_0_coord_sq_bounds
#print axioms BerggrenZeta.QuaternionNormBounds.Q15_1_coord_sq_bounds
#print axioms BerggrenZeta.QuaternionNormBounds.Q15_0_coord_sq_le_of_le
#print axioms BerggrenZeta.QuaternionNormBounds.Q15_1_coord_sq_le_of_le
#print axioms BerggrenZeta.QuaternionNormBounds.abs_le_two_of_fifteen_mul_sq_le_sixtyfour
#print axioms BerggrenZeta.QuaternionNormBounds.abs_le_one_of_fifteen_mul_sq_le_thirtytwo
#print axioms BerggrenZeta.QuaternionNormBounds.abs_le_one_of_fifteen_mul_sq_le_sixteen
#print axioms BerggrenZeta.QuaternionNormBounds.Q15_0_coord_abs_le_of_le_four
#print axioms BerggrenZeta.QuaternionNormBounds.Q15_1_coord_abs_le_of_le_four

-- Round 34 Track 1: Brandt matrices for B_{11,infty} and Hecke commutativity
#print axioms BerggrenZeta.BrandtHeckeCommutativity.B2_mul_B3_eq_B3_mul_B2
#print axioms BerggrenZeta.BrandtHeckeCommutativity.B2_mul_B5_eq_B5_mul_B2
#print axioms BerggrenZeta.BrandtHeckeCommutativity.B3_mul_B5_eq_B5_mul_B3
#print axioms BerggrenZeta.BrandtHeckeCommutativity.pairwise_commute
#print axioms BerggrenZeta.BrandtHeckeCommutativity.common_eisenstein_eigenvector
#print axioms BerggrenZeta.BrandtHeckeCommutativity.common_cusp_eigenvector
#print axioms BerggrenZeta.BrandtHeckeCommutativity.common_eisenstein_left_eigenvector
#print axioms BerggrenZeta.BrandtHeckeCommutativity.common_cusp_left_eigenvector
#print axioms BerggrenZeta.BrandtHeckeCommutativity.trace_eq_p_add_one_add_ap
#print axioms BerggrenZeta.BrandtHeckeCommutativity.det_eq_p_add_one_mul_ap
#print axioms BerggrenZeta.BrandtHeckeCommutativity.ramanujan_petersson_2
#print axioms BerggrenZeta.BrandtHeckeCommutativity.ramanujan_petersson_3
#print axioms BerggrenZeta.BrandtHeckeCommutativity.ramanujan_petersson_5
#print axioms BerggrenZeta.BrandtHeckeCommutativity.ramanujan_petersson_all
#print axioms BerggrenZeta.BrandtHeckeCommutativity.repCount_Q0_5
#print axioms BerggrenZeta.BrandtHeckeCommutativity.repCount_Q1_5
#print axioms BerggrenZeta.BrandtHeckeCommutativity.Q0_coord_bounds_of_eq_five
#print axioms BerggrenZeta.BrandtHeckeCommutativity.Q1_coord_bounds_of_eq_five
#print axioms BerggrenZeta.BrandtHeckeCommutativity.thetaVec2_eq_repCount
#print axioms BerggrenZeta.BrandtHeckeCommutativity.thetaVec3_eq_repCount
#print axioms BerggrenZeta.BrandtHeckeCommutativity.thetaVec5_eq_repCount
#print axioms BerggrenZeta.BrandtHeckeCommutativity.B2_mulVec_thetaAt1
#print axioms BerggrenZeta.BrandtHeckeCommutativity.B3_mulVec_thetaAt1
#print axioms BerggrenZeta.BrandtHeckeCommutativity.B5_mulVec_thetaAt1
#print axioms BerggrenZeta.BrandtHeckeCommutativity.B2_mulVec_thetaVec2

-- Round 34 Track 1: general-dimension zonal Gegenbauer tower and d=24 instantiation
#print axioms BerggrenZeta.Gegenbauer24DTower.cD_recurrence
#print axioms BerggrenZeta.Gegenbauer24DTower.eval_Zpoly
#print axioms BerggrenZeta.Gegenbauer24DTower.laplacianPoly_monomial
#print axioms BerggrenZeta.Gegenbauer24DTower.laplacianPoly_Zpoly
#print axioms BerggrenZeta.Gegenbauer24DTower.eval_laplacianPoly_Zpoly
#print axioms BerggrenZeta.Gegenbauer24DTower.lambdaD_24
#print axioms BerggrenZeta.Gegenbauer24DTower.laplacianPoly_Zpoly24
#print axioms BerggrenZeta.Gegenbauer24DTower.eval_laplacianPoly_Zpoly24
#print axioms BerggrenZeta.Gegenbauer24DTower.P2_24_eq_Z24
#print axioms BerggrenZeta.Gegenbauer24DTower.laplacianPoly_P2_24
#print axioms BerggrenZeta.Gegenbauer24DTower.rising_three
#print axioms BerggrenZeta.Gegenbauer24DTower.cD_eight_eq_c
