import GL3LLC.Main
import Mathlib.Util.AssertNoSorry

/-!
# Current manuscript-facing trust checks

This module belongs to the default build through `GL3LLC.lean`. The printed
axioms expose the trust boundary, and the commands below reject any additional
axiom in the completed sublemmas and the two correspondence theorems.
The trust checks are separate from the remaining paper-specific proof
obligations reported in CurrentStatus.
-/

#print axioms GL3LLC.Section17IwahoriFixedVector.exists_inverse_twist_fixed_vector
#print axioms GL3LLC.Section17IwahoriTrace.character_scalar_approximation
#print axioms GL3LLC.Section17LoweringDeterminantCharacter.exists_lowering_character_for_iwahori
#print axioms GL3LLC.Section17LoweringUnitLayer.exists_lowering_character
#print axioms GL3LLC.Section17DeterminantDepth.integral_matrix_expansion_and_depth
#print axioms GL3LLC.Section17LoweringDeterminantCharacter.exists_lowering_character_for_matrices
#print axioms GL3LLC.Section17LoweringDeterminantCharacter.exists_lowering_character_for_integral_matrices
#print axioms GL3LLC.BoundaryResidueRootPlane.boundaryRootModule_card
#print axioms GL3LLC.BoundaryResidueRootPlane.boundaryRootModule_finrank
#print axioms GL3LLC.BoundaryResidueRootPlane.boundaryResidueSplittingPlane
#print axioms GL3LLC.BoundaryResidueRootPlane.boundary_octic_splits_of_residue_splits
#print axioms GL3LLC.StationaryFieldFormalBridge.trace_character_certificate_of_norm_dual
#print axioms GL3LLC.StationaryNormalizedCubicFinalCompletion.normalized_cubic_stationary_phase_eq_correctionValue
#print axioms GL3LLC.GL3_main_theorem

run_cmd do
  for decl in [
      ``GL3LLC.Section17IwahoriFixedVector.exists_inverse_twist_fixed_vector,
      ``GL3LLC.Section17IwahoriTrace.character_scalar_approximation,
      ``GL3LLC.Section17LoweringDeterminantCharacter.exists_lowering_character_for_iwahori,
      ``GL3LLC.Section17LoweringUnitLayer.exists_lowering_character,
      ``GL3LLC.Section17DeterminantDepth.integral_matrix_expansion_and_depth,
      ``GL3LLC.Section17LoweringDeterminantCharacter.exists_lowering_character_for_matrices,
      ``GL3LLC.Section17LoweringDeterminantCharacter.exists_lowering_character_for_integral_matrices,
      ``GL3LLC.BoundaryResidueRootPlane.boundaryRootModule_card,
      ``GL3LLC.BoundaryResidueRootPlane.boundaryRootModule_finrank,
      ``GL3LLC.BoundaryResidueRootPlane.boundaryResidueSplittingPlane,
      ``GL3LLC.BoundaryResidueRootPlane.boundary_octic_splits_of_residue_splits,
      ``GL3LLC.StationaryFieldFormalBridge.trace_character_certificate_of_norm_dual,
      ``GL3LLC.GL3_main_theorem] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.StationaryNormalizedCubicFinalCompletion.normalized_cubic_stationary_phase_eq_correctionValue

/- The actual stationary application is allowed exactly the two recorded
DVR inputs, in addition to Lean's standard foundations. -/
#print axioms GL3LLC.StationaryCanonicalNormalizedCubic.exists_canonical_normalized_cubic_stationary_identity_all_depths
#print axioms GL3LLC.StationaryActualPrincipalFactor.actual_principal_factors_congruent_at_correction_depth
#print axioms GL3LLC.StationaryCorrectionCoordinateEvaluation.ringUnitCorrectionCharacter_eq_of_approximate_coordinate

run_cmd do
  for decl in [
      ``GL3LLC.StationaryCanonicalNormalizedCubic.exists_canonical_normalized_cubic_stationary_identity_all_depths,
      ``GL3LLC.StationaryActualPrincipalFactor.actual_principal_factors_congruent_at_correction_depth,
      ``GL3LLC.StationaryCorrectionCoordinateEvaluation.ringUnitCorrectionCharacter_eq_of_approximate_coordinate] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
          ax == ``GL3LLC.teichmuller_add_error_mem_lattice_three ||
          ax == ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.StationaryNormalizedCubicKappa.exists_normalized_cubic_stationary_phase_eq_actual_kappa
#print axioms GL3LLC.StationaryZeroCoefficient.zero_coefficient_stationary_identity

run_cmd do
  for decl in [
      ``GL3LLC.StationaryNormalizedCubicKappa.exists_normalized_cubic_stationary_phase_eq_actual_kappa,
      ``GL3LLC.StationaryZeroCoefficient.zero_coefficient_stationary_identity] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
          ax == ``GL3LLC.teichmuller_add_error_mem_lattice_three ||
          ax == ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three do
        throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.StationaryNormalizedCubicKappa.exists_normalized_cubic_stationary_phase_eq_actual_kappa

/- The concrete Iwahori, scalar-selection and representation-preservation
proofs have no external mathematical axioms. -/
#print axioms GL3LLC.Section17ScalarApproximation.exists_iwahori_scalar_approximation
#print axioms GL3LLC.Section17Supercuspidal.IsSupercuspidal.inverseDeterminantTwist_of_conductor
run_cmd do
  for decl in [
      ``GL3LLC.Section17StratumConjugation.standardize_occurring_iwahori_eigenvector,
      ``GL3LLC.Section17ActualSelfTwists.unramifiedSelfTwistNumber_inverseDeterminantTwist,
      ``GL3LLC.Section17IwahoriPowers.det_mem_lattice,
      ``GL3LLC.Section17IwahoriPowers.three_mul_iff_uniformizer_pow_smul,
      ``GL3LLC.Section17IwahoriPowers.ord_det_one_add_eq_zero,
      ``GL3LLC.Section17IwahoriFixedGroup.exists_inverse_twist_iwahori_fixed_vector,
      ``GL3LLC.Section17ScalarApproximation.exists_iwahori_scalar_approximation,
      ``GL3LLC.Section17Supercuspidal.IsSupercuspidal.inverseDeterminantTwist_of_conductor] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {decl}"

/- Classical depth/Swan invariants and their two explicitly cited laws are
allowed only in the conductor application; this does not widen the earlier
stationary or elementary proof allowlists. -/
#print axioms GL3LLC.Section17ClassicalDepth.swan_le_of_iwahori_fixed
#print axioms GL3LLC.Section17ActualConductorLowering.exists_lower_swan_inverse_twist_of_deep_character
run_cmd do
  for decl in [
      ``GL3LLC.Section17ClassicalDepth.swan_le_of_iwahori_fixed,
      ``GL3LLC.Section17ActualConductorLowering.exists_lower_swan_inverse_twist,
      ``GL3LLC.Section17ActualConductorLowering.exists_lower_swan_inverse_twist_of_deep_character] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
          ax == ``GL3LLC.Section17ClassicalDepth.depth ||
          ax == ``GL3LLC.Section17ClassicalDepth.swanConductor ||
          ax == ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed ||
          ax == ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth do
        throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.Section17ActualConductorLowering.exists_lower_swan_inverse_twist_of_deep_character

/- The actual all-representations lowering theorem adds precisely the
source-checked classical simple-type existence input. -/
#print axioms GL3LLC.Section17ActualTwistMinimum.exists_supercuspidal_twist_minimum
#print axioms GL3LLC.Section17AutomorphicLoweringActual.exists_prime_to_three_swan_twist
run_cmd do
  for decl in [
      ``GL3LLC.Section17ActualTwistMinimum.exists_supercuspidal_twist_minimum,
      ``GL3LLC.Section17AutomorphicLoweringActual.exists_strictly_lower_swan_twist,
      ``GL3LLC.Section17AutomorphicLoweringActual.exists_prime_to_three_swan_twist] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
          ax == ``GL3LLC.Section17ClassicalDepth.depth ||
          ax == ``GL3LLC.Section17ClassicalDepth.swanConductor ||
          ax == ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed ||
          ax == ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth ||
          ax == ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data do
        throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.Section17AutomorphicLoweringActual.exists_prime_to_three_swan_twist

/- Actual cubic stationary summation uses the already proved finite
Lamprecht formulas. It requires no new external mathematical axiom. -/
#print axioms GL3LLC.StationaryCubicComplete.exists_cubic_stationary_sum_all_twists
#print axioms GL3LLC.StationaryGaussianNormalization.stationaryGaussian_eq_normalized_even
run_cmd do
  for decl in [
      ``GL3LLC.StationaryCubicNormExpansion.norm_one_add_cubic,
      ``GL3LLC.StationaryNormTwistQuadratic.norm_twist_quadratic_on_stationary_units,
      ``GL3LLC.StationaryNormDualAllDepths.exists_stationary_norm_dual,
      ``GL3LLC.StationaryQuadraticConductor.conductor_of_quadratic_linearization,
      ``GL3LLC.StationaryTwistedQuadratic.twisted_quadratic_order_and_conductor,
      ``GL3LLC.StationaryScalarShift.scalar_shift_of_depth_complex,
      ``GL3LLC.StationaryEvenLocalConstant.deltaFinite_eq_linearizer_even,
      ``GL3LLC.StationaryOddLocalConstant.deltaFinite_eq_quadratic_odd,
      ``GL3LLC.StationaryOneTermEvaluation.deltaFinite_eq_scalar_shift_even,
      ``GL3LLC.StationaryGaussianEvaluation.deltaFinite_eq_scalar_shift_odd,
      ``GL3LLC.StationaryCubicOneTerm.exists_cubic_stationary_sum_one_term,
      ``GL3LLC.StationaryCubicGaussian.exists_cubic_stationary_sum_gaussian,
      ``GL3LLC.StationaryTameTwist.tame_twisted_quadratic_and_conductor,
      ``GL3LLC.StationaryCubicTameSummation.exists_tame_cubic_stationary_sum,
      ``GL3LLC.StationaryCubicSummation.exists_cubic_stationary_sum,
      ``GL3LLC.StationaryCubicComplete.exists_cubic_stationary_sum_all_twists,
      ``GL3LLC.StationaryGaussianNormalization.stationaryGaussian_eq_normalized_even] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.StationaryCubicComplete.exists_cubic_stationary_sum_all_twists
assert_no_sorry GL3LLC.StationaryGaussianNormalization.stationaryGaussian_eq_normalized_even

/- The actual local-constant/kappa composition retains precisely the two
previously recorded DVR inputs; no stationary-sum axiom is allowed. -/
#print axioms GL3LLC.StationaryNormalizedCubicLocalConstant.exists_normalized_cubic_local_constant
run_cmd do
  let decl := ``GL3LLC.StationaryNormalizedCubicLocalConstant.exists_normalized_cubic_local_constant
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
        ax == ``GL3LLC.teichmuller_add_error_mem_lattice_three ||
        ax == ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three do
      throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.StationaryNormalizedCubicLocalConstant.exists_normalized_cubic_local_constant

/- The actual derivative residue and Gaussian close the manuscript's
normalization. The cubic summation endpoint uses foundations only. -/
#print axioms GL3LLC.StationaryCubicManuscript.exists_cubic_stationary_sum_manuscript
run_cmd do
  for decl in [
      ``GL3LLC.StationaryLeadingTrace.trace_uniformizer_sq_div_derivative,
      ``GL3LLC.StationaryLeadingTrace.character_teichmuller_uniformizer_neg_w,
      ``GL3LLC.StationaryGaussianResidue.exists_stationaryGaussian_residue,
      ``GL3LLC.StationaryManuscriptGaussian.exists_stationaryGaussian_eq_manuscript,
      ``GL3LLC.StationaryCubicManuscript.exists_cubic_stationary_sum_manuscript] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.StationaryNormalizedCubicManuscript.exists_normalized_cubic_manuscript_local_constant
run_cmd do
  let decl := ``GL3LLC.StationaryNormalizedCubicManuscript.exists_normalized_cubic_manuscript_local_constant
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
        ax == ``GL3LLC.teichmuller_add_error_mem_lattice_three ||
        ax == ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three do
      throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.StationaryCubicManuscript.exists_cubic_stationary_sum_manuscript
assert_no_sorry GL3LLC.StationaryNormalizedCubicManuscript.exists_normalized_cubic_manuscript_local_constant

#print axioms GL3LLC.CubicQuadraticGauss.G_div_two_cube
run_cmd do
  for decl in [
      ``GL3LLC.CubicQuadraticGauss.G_eq_quadraticChar_mul,
      ``GL3LLC.CubicQuadraticGauss.G_one_sq,
      ``GL3LLC.CubicQuadraticGauss.G_div_two_cube,
      ``GL3LLC.CubicQuadraticGauss.manuscriptGaussian_even_cube] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.CubicQuadraticGauss.G_div_two_cube

#print axioms GL3LLC.CubicDiscriminantSquareClass.exists_discriminant_square_factor
run_cmd do
  let decl := ``GL3LLC.CubicDiscriminantSquareClass.exists_discriminant_square_factor
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.CubicDiscriminantSquareClass.exists_discriminant_square_factor

/- Fröhlich–Queyrut is allowed only in its actual finite local-constant
application. The trace-zero and square-in-base constructions use foundations. -/
#print axioms GL3LLC.QuadraticCubicCharacterDelta.deltaFinite_eq_one_of_cube_eq_one
run_cmd do
  for decl in [
      ``GL3LLC.QuadraticCubicCharacterDelta.exists_ne_zero_trace_zero,
      ``GL3LLC.QuadraticCubicCharacterDelta.sq_eq_neg_norm_of_trace_zero,
      ``GL3LLC.QuadraticCubicCharacterDelta.exists_trace_zero_unit_sq_base] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {decl}"
  let decl := ``GL3LLC.QuadraticCubicCharacterDelta.deltaFinite_eq_one_of_cube_eq_one
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
        ax == ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero do
      throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.QuadraticCubicCharacterDelta.deltaFinite_eq_one_of_cube_eq_one

/- The actual norm-residue, conductor, and finite Gaussian computations
introduce no external mathematical axiom. -/
#print axioms GL3LLC.CubicNormResidue.integralNorm_residue_eq_cube
#print axioms GL3LLC.QuadraticResidueLocalConstant.deltaFinite_eq_G_one
run_cmd do
  for decl in [
      ``GL3LLC.CubicNormResidue.norm_uniformizer,
      ``GL3LLC.CubicNormResidue.integralNorm_residue_eq_cube,
      ``GL3LLC.QuadraticResidueLocalConstant.isConductor_one_of_quadratic_units,
      ``GL3LLC.QuadraticResidueLocalConstant.deltaFinite_eq_uniformizer_inv,
      ``GL3LLC.QuadraticResidueLocalConstant.deltaFinite_eq_G_one,
      ``GL3LLC.CubicGaussianTransport.G_ringEquiv,
      ``GL3LLC.CubicGaussianTransport.manuscriptGaussian_transport,
      ``GL3LLC.CubicQuadraticParity.quadratic_constants_parity] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {decl}"

/- The discriminant character is the actual quadratic norm character of
its actual basis discriminant. Only the general classical norm-character
existence/tame-symbol theorem is permitted in this comparison. -/
#print axioms GL3LLC.CubicDiscriminantGaussian.exists_discriminant_gaussian_comparison
run_cmd do
  for decl in [
      ``GL3LLC.QuadraticNormCharacterProperties.quadraticNormCharacter_eq_of_mul_sq,
      ``GL3LLC.CubicDiscriminantCharacter.discriminantCharacter_tame_formula,
      ``GL3LLC.CubicDiscriminantCharacter.discriminantCharacter_even,
      ``GL3LLC.CubicDiscriminantCharacter.discriminantCharacter_odd,
      ``GL3LLC.CubicDiscriminantLocalConstant.exists_discriminant_local_constant,
      ``GL3LLC.CubicDiscriminantNormValue.exists_discriminantCharacter_norm_value,
      ``GL3LLC.CubicDiscriminantGaussian.exists_discriminant_gaussian_comparison] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
          ax == ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter do
        throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.CubicDiscriminantGaussian.exists_discriminant_gaussian_comparison

/- The all-integer extension closes the manuscript's unrestricted valuation
scope without introducing any new classical input. -/
run_cmd do
  for decl in [
      ``GL3LLC.CubicQuadraticParityInt.quadratic_constants_parity_nat_int,
      ``GL3LLC.CubicGaussianInteger.manuscriptGaussianInt_natCast,
      ``GL3LLC.CubicGaussianInteger.manuscriptGaussianInt_transport] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms GL3LLC.CubicDiscriminantGaussianInt.exists_discriminant_gaussian_comparison
run_cmd do
  let decl := ``GL3LLC.CubicDiscriminantGaussianInt.exists_discriminant_gaussian_comparison
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
        ax == ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter do
      throwError "Unexpected axiom {ax} in {decl}"
assert_no_sorry GL3LLC.CubicDiscriminantGaussianInt.exists_discriminant_gaussian_comparison

/- Actual finite-representation infrastructure introduces no new axiom. -/
run_cmd do
  for decl in [
      ``GL3LLC.FiniteGaloisRepresentations.lineRep_finrank,
      ``GL3LLC.FiniteGaloisRepresentations.permRep_finrank,
      ``GL3LLC.FiniteGaloisRepresentations.indRep,
      ``GL3LLC.FiniteGaloisRepresentations.permutationSign_sq] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {decl}"

/- Checkpoint: actual embedding/fixed-field/trace constructions have only
Lean's foundational axioms. -/
#print axioms GL3LLC.ArtinTraceCharacter.traceAddCharData_apply
#print axioms GL3LLC.CubicDiscriminantFixedField.fixedField_localField
run_cmd do
  for decl in [
      ``GL3LLC.CubicEmbeddingRepresentation.embeddingAction_pretransitive,
      ``GL3LLC.CubicEmbeddingRepresentation.embeddingRepresentation_finrank,
      ``GL3LLC.CubicDiscriminantFixedField.fixedField_localField,
      ``GL3LLC.CubicDiscriminantFixedField.fixedField_finrank_eq_two,
      ``GL3LLC.CubicDiscriminantFixedField.fixedFieldGroupEquiv_comp_inclusion,
      ``GL3LLC.CubicFixedFieldConjugation.fixedFieldConjugation_restrictScalars,
      ``GL3LLC.CubicFixedFieldConjugation.fixedFieldCharacter_conjugation,
      ``GL3LLC.ArtinTraceCharacter.compTrace_ne_one,
      ``GL3LLC.ArtinTraceCharacter.traceAddCharData_apply] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} in {decl}"

/- The base-triviality application uses only actual finite reciprocity,
its continuity, and general conjugation naturality. -/
#print axioms GL3LLC.CubicFixedFieldConjugation.reciprocityCharacter_trivial_on_base
run_cmd do
  let decl := ``GL3LLC.CubicFixedFieldConjugation.reciprocityCharacter_trivial_on_base
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
        ax == ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity ||
        ax == ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback ||
        ax == ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation do
      throwError "Unexpected axiom {ax} in {decl}"

/- The actual Artin rank-one deductions use precisely rank-one
compatibility and the previously recorded quadratic FQ theorem. -/
#print axioms GL3LLC.ArtinRankOne.rootNumber_line_mul_inverse_eq_one
#print axioms GL3LLC.ArtinRankOne.rootNumber_line_eq_one_of_quadratic_base_trivial
run_cmd do
  for decl in [
      ``GL3LLC.ArtinRankOne.rootNumber_line_one,
      ``GL3LLC.ArtinRankOne.rootNumber_line_mul_inverse_eq_one,
      ``GL3LLC.ArtinRankOne.rootNumber_line_eq_one_of_quadratic_base_trivial] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound ||
          ax == ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity ||
          ax == ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback ||
          ax == ``GL3LLC.ClassicalArtinLocalConstants.rootNumber ||
          ax == ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line ||
          ax == ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero do
        throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.ArtinRankOne.rootNumber_line_eq_one_of_quadratic_base_trivial
assert_no_sorry GL3LLC.CubicFixedFieldConjugation.reciprocityCharacter_trivial_on_base

/- Cubic induction, the determinant and the deep stationary calculation.
Keep each scope separate so that, for example, the determinant version of
the induction lemma cannot depend on quadratic norm-character theory. -/
#print axioms GL3LLC.CubicInductionConstant.determinantCharacter_ind_one
#print axioms GL3LLC.CubicInductionConstant.discriminantDet_eq_basis
#print axioms GL3LLC.CubicInductionConstant.langlandsConstant_eq_deltaFinite_det
#print axioms GL3LLC.CubicInductionConstant.langlandsConstant_eq_deltaFinite
#print axioms GL3LLC.CubicInductionConstant.exists_langlandsConstant_gaussian
#print axioms GL3LLC.CubicDeepStationary.exists_deep_twisted_local_constant
#print axioms GL3LLC.CubicInductionConstant.lambdaOver_independent

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let stabilizer := ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer :: foundations
  let inductionInputs := stabilizer ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition]
  let normInputs := [
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter]
  let dvrInputs := [``GL3LLC.teichmuller_add_error_mem_lattice_three,
      ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three]
  let weilInputs := inductionInputs ++ normInputs ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity]
  let inertiaInputs := foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree]
  let gjInputs := [
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation]
  let typeInputs := [
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.compact_induction]
  let classificationInputs := [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.type_space]
  let comparisonInputs := weilInputs ++ inertiaInputs ++ gjInputs ++ typeInputs ++
    [``GL3LLC.LocalWeil.tame_quotient]
  let stratumInputs := [
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.ClassicalIntertwining.admissible]
  let modelInputs := foundations ++ classificationInputs ++ typeInputs ++ stratumInputs ++
      [``GL3LLC.CubicParameter.ClassicalAdjustment.adapted]
  let perturb := ``GL3LLC.CubicParameter.ClassicalAdjustment.vary
  let supercuspidalInputs := comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth]
  let checks := [
    (foundations, [
      ``GL3LLC.WittFormalTrivialization.solution_coeff,
      ``GL3LLC.WittFormalTrivialization.solution_spec,
      ``GL3LLC.WittFormalTrivialization.solution_unique,
      ``GL3LLC.WittFormalTrivialization.existsUnique,
      ``GL3LLC.WittFormalTrivialization.solution_map,
      ``GL3LLC.WittFormalTrivialization.specialized_solution_spec,
      ``GL3LLC.Fourier.symbol_degree,
      ``GL3LLC.Fourier.symbol_separable,
      ``GL3LLC.Fourier.symbol_minpoly,
      ``GL3LLC.Fourier.symbol_norm,
      ``GL3LLC.Fourier.symbol_value,
      ``GL3LLC.Fourier.symbol_unramified,
      ``GL3LLC.Fourier.exists_symbol_degree,
      ``GL3LLC.Fourier.cubic_norm_depth,
      ``GL3LLC.Fourier.sw_le_iff_trivial,
      ``GL3LLC.Fourier.norm_sw_le,
      ``GL3LLC.Fourier.mul_norm_sw_le,
      ``GL3LLC.Fourier.twistCoefficient_ord,
      ``GL3LLC.Fourier.twistCoefficient_map,
      ``GL3LLC.Fourier.high_leading_residue,
      ``GL3LLC.Fourier.low_leading_residue,
      ``GL3LLC.Fourier.laurent_G,
      ``GL3LLC.Fourier.low_G,
      ``GL3LLC.Fourier.high_G,
      ``GL3LLC.Fourier.high_stationary,
      ``GL3LLC.Fourier.high_stationary_cube,
      ``GL3LLC.Fourier.central_formula,
      ``GL3LLC.Fourier.shifted_unit,
      ``GL3LLC.Fourier.shifted_residue,
      ``GL3LLC.Fourier.isUnit_iff_coeff_order,
      ``GL3LLC.Fourier.unit_add_of_order_lt,
      ``GL3LLC.Fourier.exists_substitution_of_domain,
      ``GL3LLC.Fourier.exists_substitution,
      ``GL3LLC.Fourier.specializeUnit_order,
      ``GL3LLC.Fourier.leading_constant,
      ``GL3LLC.Fourier.relativeResidue_spec,
      ``GL3LLC.Fourier.deformed_orders,
      ``GL3LLC.Fourier.regular_shift,
      ``GL3LLC.Fourier.norm_quadratic,
      ``GL3LLC.Fourier.trace_absolute,
      ``GL3LLC.Fourier.weightFactor_ne_zero,
      ``GL3LLC.Fourier.residualGauss_ne_zero,
      ``GL3LLC.Fourier.Evaluation.decompose,
      ``GL3LLC.Fourier.Evaluation.unitPart_ord,
      ``GL3LLC.Fourier.Evaluation.tame_lines,
      ``GL3LLC.Fourier.Evaluation.character_evaluation,
      ``GL3LLC.LocalWeil.scalar_swan_le,
      ``GL3LLC.LocalWeil.upperSet_antitone,
      ``GL3LLC.LocalWeil.upperSet_conj,
      ``GL3LLC.LocalWeil.upperFixed_stable,
      ``GL3LLC.LocalWeil.upperFixed_dichotomy,
      ``GL3LLC.Fourier.MinimalComplex.split_differentials,
      ``GL3LLC.Fourier.MinimalComplex.exists_splitting,
      ``GL3LLC.Fourier.MinimalComplex.finite_free,
      ``GL3LLC.Fourier.MinimalComplex.base_change,
      ``GL3LLC.Fourier.RelativeBasis.expansion_bijective,
      ``GL3LLC.Fourier.RelativeBasis.powerBasis,
      ``GL3LLC.Fourier.RelativeBasis.derivative_eq_mul_unit,
      ``GL3LLC.Fourier.RelativeBasis.principal_depth,
      ``GL3LLC.Fourier.RelativeBasis.finite_etale,
      ``GL3LLC.Fourier.RelativeBasis.exists_finite_etale]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.symbol_lift_unramified]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.symbol_geometric]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.tame_symbol]),
    (foundations ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.Fourier.match_of_induction,
      ``GL3LLC.Fourier.central_of_match]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.generic_match]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection], [
      ``GL3LLC.Fourier.sigma_det_lt,
      ``GL3LLC.Fourier.sigma_det_bound]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.linearizes_of_fil,
      ``GL3LLC.Fourier.linearizes_of_standard]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.linearizes_baseChange,
      ``GL3LLC.Fourier.exists_family_linearizer]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.Fourier.automorphic_value]),
    (foundations ++ [
      ``GL3LLC.Fourier.hasseDavenportLift], [
      ``GL3LLC.Fourier.gauss_lift,
      ``GL3LLC.Fourier.signed_residual_lift,
      ``GL3LLC.Fourier.gauss_family]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.automorphic_family]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.zeroDet_spec,
      ``GL3LLC.Fourier.zeroDet_value]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.zeroDet_tame,
      ``GL3LLC.Fourier.secondLine_tame]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.determinantValue_eq]),
    (foundations ++ [
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.determinant_twist_bound,
      ``GL3LLC.LocalWeil.upper_line,
      ``GL3LLC.LocalWeil.determinant_swan_le,
      ``GL3LLC.LocalWeil.upper_twist_bound,
      ``GL3LLC.LocalWeil.distinct_break_twist]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection], [
      ``GL3LLC.Fourier.determinantValue_parameter]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection], [
      ``GL3LLC.LocalWeil.prime_det_lt,
      ``GL3LLC.LocalWeil.prime_det_bound]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.last_jump], [
      ``GL3LLC.LocalWeil.single_break,
      ``GL3LLC.LocalWeil.upper_trivial]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion], [
      ``GL3LLC.WittPolar.IsCharacter.baseChange]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.WittPolar.character_baseChange,
      ``GL3LLC.WittPolar.represents_baseChange_iff,
      ``GL3LLC.WittPolar.Represents.baseChange]),
    (foundations, [
      ``GL3LLC.Fourier.cycleUnit_coeff,
      ``GL3LLC.Fourier.cycleUnit_character,
      ``GL3LLC.Fourier.linear_gauss,
      ``GL3LLC.Fourier.linear_unramified,
      ``GL3LLC.Fourier.traceSum_polynomial,
      ``GL3LLC.Fourier.finiteGaussSum_norm_sq,
      ``GL3LLC.Fourier.inertia_det_twist,
      ``GL3LLC.Fourier.gauss_norm,
      ``GL3LLC.Fourier.rank_one_finite_formula,
      ``GL3LLC.Fourier.residuePsi_ne_one,
      ``GL3LLC.Fourier.dt_conductor,
      ``GL3LLC.Fourier.baseChange_conductor,
      ``GL3LLC.Fourier.baseChange_sw,
      ``GL3LLC.Fourier.baseChange_tame,
      ``GL3LLC.Fourier.baseChange_parameter,
      ``GL3LLC.Fourier.baseChange_constant,
      ``GL3LLC.Fourier.baseChange_id,
      ``GL3LLC.Fourier.polynomial_approx,
      ``GL3LLC.Fourier.dt_scale,
      ``GL3LLC.Fourier.logDt_eq,
      ``GL3LLC.Fourier.trace_dt,
      ``GL3LLC.FourierNewton.G_norm_sq,
      ``GL3LLC.FourierNewton.G_ne_zero,
      ``GL3LLC.LaurentConstants.Extension.degree,
      ``GL3LLC.LaurentConstants.Extension.ramification,
      ``GL3LLC.LaurentConstants.Extension.residue,
      ``GL3LLC.LaurentConstants.Extension.autEquiv,
      ``GL3LLC.LaurentConstants.Extension.norm_parameter,
      ``GL3LLC.LaurentConstants.Extension.norm_constant,
      ``GL3LLC.LaurentConstants.Extension.trace_coeff,
      ``GL3LLC.LaurentEmbedding.Extension.trace_residue_general]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection], [
      ``GL3LLC.Fourier.sigma_twist_swan]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.smooth_line,
      ``GL3LLC.Fourier.atParameter_rec]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.irreducible_line]),
    (foundations ++ [
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.epsilon_line,
      ``GL3LLC.Fourier.line_artin,
      ``GL3LLC.Fourier.line_central]),
    (foundations ++ [
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.line_swan,
      ``GL3LLC.Fourier.numerical_line,
      ``GL3LLC.Fourier.linear_numerical]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.line_inertia_det]),
    (foundations ++ [
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.unramified_frobenius,
      ``GL3LLC.Fourier.numerical_unramified]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central], [
      ``GL3LLC.Fourier.numerical_eq]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.total_rank,
      ``GL3LLC.Fourier.artin_total]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.fromTwist_numerical,
      ``GL3LLC.Fourier.phi_numerical,
      ``GL3LLC.Fourier.rank_one_bridge,
      ``GL3LLC.Fourier.lineD_formula,
      ``GL3LLC.Fourier.lineD_one,
      ``GL3LLC.Fourier.traceDet_linear,
      ``GL3LLC.Fourier.traceDet_polynomial,
      ``GL3LLC.Fourier.traceDet_ne_zero,
      ``GL3LLC.Fourier.polynomial_ratio]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.familyTame_zero,
      ``GL3LLC.Fourier.familyGamma_zero]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.family_parameter_zero]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.familyGamma_sw]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.constant_family]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.finite_induced]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.finite_twist_induced]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.determinant_epsilon,
      ``GL3LLC.Fourier.determinant_epsilon_three]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.induced_inertia_finrank,
      ``GL3LLC.Fourier.induced_inertia_action,
      ``GL3LLC.Fourier.induced_inertia_det]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.induced_numerical,
      ``GL3LLC.Fourier.induction_compatibility]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.induced_exponents]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.induced_scalar,
      ``GL3LLC.Fourier.substitution_scalar,
      ``GL3LLC.Fourier.finite_extension_fourier]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso], [
      ``GL3LLC.Fourier.numerical_iso]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer], [
      ``GL3LLC.Fourier.degree_one_induction]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.degree_one_numerical]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.substitution_one]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.rank_one_coordinate]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection], [
      ``GL3LLC.LocalWeil.prime_twist_swan]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.LocalWeil.central_scale_at,
      ``GL3LLC.RankThree.Weil.central_scale]),
    (foundations, [
      ``GL3LLC.Fourier.gaussian_eq_G,
      ``GL3LLC.Fourier.gaussian_sq,
      ``GL3LLC.Fourier.gaussian_fourth,
      ``GL3LLC.Fourier.gaussian_norm,
      ``GL3LLC.Fourier.simple_of_subobjects,
      ``GL3LLC.Fourier.smooth_of_monodromy,
      ``GL3LLC.Fourier.unramified_norm,
      ``GL3LLC.Fourier.legendre,
      ``GL3LLC.Fourier.legendre_square,
      ``GL3LLC.Fourier.rational_monomial,
      ``GL3LLC.Fourier.rational_critical,
      ``GL3LLC.Fourier.rational_deformedT,
      ``GL3LLC.Fourier.parameterUnit_ord,
      ``GL3LLC.Fourier.psiDt_apply,
      ``GL3LLC.Fourier.psiDt_conductor,
      ``GL3LLC.Fourier.gammaDt_coe,
      ``GL3LLC.Fourier.finiteGaussSummand_dt,
      ``GL3LLC.Fourier.jetUnit_coeff,
      ``GL3LLC.Fourier.jetEquiv,
      ``GL3LLC.Fourier.jetEquiv_apply,
      ``GL3LLC.CubicQuadraticPullback.norm_square,
      ``GL3LLC.LaurentEmbedding.Extension.discriminant_square,
      ``GL3LLC.FourierNewton.phase_split,
      ``GL3LLC.FourierNewton.newton,
      ``GL3LLC.FourierNewton.sum_inv_pow,
      ``GL3LLC.FourierNewton.sum_eval_inv_map,
      ``GL3LLC.FourierNewton.truncatedPhase_eq,
      ``GL3LLC.FourierNewton.polynomial_sum,
      ``GL3LLC.FourierNewton.polynomial_sum_linear,
      ``GL3LLC.FourierNewton.linearSum_zero_inv]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.Q_geometric,
      ``GL3LLC.Fourier.Q_unramified]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.swan_unramified]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.LocalWeil.artinConductor], [
      ``GL3LLC.Fourier.Laumon.cycles_simple]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.transform_simple]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.input_properties]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.raw_properties]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient], [
      ``GL3LLC.Fourier.basic_properties]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient], [
      ``GL3LLC.Fourier.fourier_basic_properties]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.critical_parameter]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.finite_inducing_line]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion], [
      ``GL3LLC.Fourier.unramified_induction]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.finite_input]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter], [
      ``GL3LLC.Fourier.legendre_kummer,
      ``GL3LLC.CubicQuadraticPullback.compNorm,
      ``GL3LLC.QuadraticNormCharacterProperties.quadraticNormCharacter_mul,
      ``GL3LLC.QuadraticNormCharacterProperties.quadraticNormCharacter_symm,
      ``GL3LLC.LaurentEmbedding.Extension.discriminant_compNorm]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter], [
      ``GL3LLC.Fourier.stationaryLine_eq,
      ``GL3LLC.LaurentEmbedding.Extension.discriminantDet_compNorm]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.projection]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion], [
      ``GL3LLC.Fourier.undo_discriminant]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.generic_induction,
      ``GL3LLC.Fourier.deformed_induction]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.WittPolar.exists_primitive,
      ``GL3LLC.WittPolar.lift_character_cyclic]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.LocalWeil.cyclic_trivialization]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.LaurentEmbedding.Extension.deformed_type,
      ``GL3LLC.LaurentEmbedding.Extension.deformation_of_adapted]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.LaurentEmbedding.Extension.deformed_type_zero]),
    (foundations, [
      ``GL3LLC.LaurentEmbedding.existsUnique_expansion,
      ``GL3LLC.LaurentEmbedding.expansion_orderTop_iff,
      ``GL3LLC.LaurentEmbedding.basis_apply,
      ``GL3LLC.LaurentEmbedding.basis_repr,
      ``GL3LLC.LaurentEmbedding.finrank,
      ``GL3LLC.LaurentEmbedding.derivative_embed,
      ``GL3LLC.LaurentEmbedding.different_eq,
      ``GL3LLC.LaurentEmbedding.different_orderTop,
      ``GL3LLC.LaurentEmbedding.isSeparable_iff,
      ``GL3LLC.LaurentEmbedding.frame_realizes,
      ``GL3LLC.LaurentEmbedding.Frame.hasTrace,
      ``GL3LLC.LaurentEmbedding.Frame.connection_residue,
      ``GL3LLC.LaurentEmbedding.Extension.degree,
      ``GL3LLC.LaurentEmbedding.Extension.ramification,
      ``GL3LLC.LaurentEmbedding.Extension.residue,
      ``GL3LLC.LaurentEmbedding.Extension.different_order,
      ``GL3LLC.LaurentEmbedding.Extension.separable_iff,
      ``GL3LLC.LaurentEmbedding.Extension.purelyInseparable_iff,
      ``GL3LLC.LaurentEmbedding.Extension.tame_monomial,
      ``GL3LLC.LaurentEmbedding.Extension.tame_degree,
      ``GL3LLC.LaurentEmbedding.Extension.tame_ramification,
      ``GL3LLC.LaurentEmbedding.Extension.tame_residue,
      ``GL3LLC.LaurentEmbedding.Extension.tame_separable,
      ``GL3LLC.LaurentEmbedding.Extension.tame_different,
      ``GL3LLC.LaurentEmbedding.Extension.cubicBasis_repr,
      ``GL3LLC.LaurentEmbedding.Extension.matrix_apply,
      ``GL3LLC.LaurentEmbedding.Extension.connection_residue,
      ``GL3LLC.LaurentEmbedding.Extension.trace_residue,
      ``GL3LLC.LaurentEmbedding.Extension.trace_phase,
      ``GL3LLC.LaurentEmbedding.Extension.connection_phase,
      ``GL3LLC.LaurentEmbedding.Extension.matrix_taylor,
      ``GL3LLC.LaurentEmbedding.Extension.matrix_ratio,
      ``GL3LLC.LaurentEmbedding.Extension.matrix_beta,
      ``GL3LLC.LaurentEmbedding.Extension.matrix_ratio_taylor,
      ``GL3LLC.LaurentEmbedding.Extension.asChar_shift,
      ``GL3LLC.LaurentEmbedding.Extension.near_phase,
      ``GL3LLC.LaurentEmbedding.Extension.unitRule_iff,
      ``GL3LLC.LaurentEmbedding.Extension.unitRule_of_adapted_at,
      ``GL3LLC.LaurentEmbedding.Extension.exists_adapted_iff_unitRule,
      ``GL3LLC.LaurentEmbedding.Extension.adapted_change,
      ``GL3LLC.WittPolar.deformed_identity,
      ``GL3LLC.WittPolar.deformed_fil,
      ``GL3LLC.WittPolar.deformed_residual_fil,
      ``GL3LLC.WittPolar.relativeD_ringLast,
      ``GL3LLC.WittPolar.familyBeta_isUnit,
      ``GL3LLC.WittPolar.familyT_mul,
      ``GL3LLC.WittPolar.familyL_open,
      ``GL3LLC.WittPolar.familyT_derivative_ord,
      ``GL3LLC.WittPolar.deformed_specialization,
      ``GL3LLC.WittPolar.deformed_zero_fiber,
      ``GL3LLC.WittPolar.deformedL_open,
      ``GL3LLC.WittPolar.deformation_exponents,
      ``GL3LLC.TateTrace.HasTrace.unique,
      ``GL3LLC.TateTrace.HasTrace.commutator,
      ``GL3LLC.TateTrace.HasTrace.sandwich,
      ``GL3LLC.TateTrace.HasTrace.sandwich_zero,
      ``GL3LLC.TateTrace.HasTrace.cyclic,
      ``GL3LLC.LaurentBoundary.negative_eq_sum,
      ``GL3LLC.LaurentBoundary.boundary_sub,
      ``GL3LLC.LaurentBoundary.block_trace,
      ``GL3LLC.LaurentBoundary.bracket_change,
      ``GL3LLC.AutomorphicCubic.near_plane_eq,
      ``GL3LLC.AutomorphicCubic.adapted_transfer,
      ``GL3LLC.Fourier.norm_obstruction,
      ``GL3LLC.Fourier.ramification_dvd_swan,
      ``GL3LLC.Fourier.total_intermediate,
      ``GL3LLC.Fourier.tame_trace_conductor,
      ``GL3LLC.Fourier.admissible_of_coprime]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.LaurentEmbedding.Extension.adapted_of_unitRule]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.LaurentEmbedding.Extension.critical_adapted,
      ``GL3LLC.WittPolar.deformed_characters]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.WittPolar.deformed_characters_zero]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.induced_no_fixed]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.tame_induction]),
    (foundations, [
      ``GL3LLC.WittPolar.D_add,
      ``GL3LLC.WittPolar.D_eq_sum,
      ``GL3LLC.WittPolar.D_coeff_zero,
      ``GL3LLC.WittPolar.fil_iff_weight_le,
      ``GL3LLC.WittPolar.unique_highest,
      ``GL3LLC.WittPolar.D_ne_zero,
      ``GL3LLC.WittPolar.order_D,
      ``GL3LLC.WittPolar.D_leading,
      ``GL3LLC.WittPolar.sum_leading_ne_zero,
      ``GL3LLC.WittPolar.order_sum,
      ``GL3LLC.WittPolar.truncate_verschiebung,
      ``GL3LLC.WittPolar.add_last_coeff,
      ``GL3LLC.WittPolar.D_last,
      ``GL3LLC.WittPolar.last_add,
      ``GL3LLC.WittPolar.D_add_last,
      ``GL3LLC.WittPolar.D_critical_coeff,
      ``GL3LLC.WittPolar.residual,
      ``GL3LLC.WittPolar.residual_weight_lt,
      ``GL3LLC.WittPolar.order_critical,
      ``GL3LLC.WittPolar.standard_card,
      ``GL3LLC.WittPolar.standardEquiv,
      ``GL3LLC.WittPolar.covers_principal,
      ``GL3LLC.WittPolar.mapW_truncate,
      ``GL3LLC.WittPolar.polar_ghost,
      ``GL3LLC.WittPolar.exp_argument,
      ``GL3LLC.WittPolar.critical_cases,
      ``GL3LLC.WittPolar.D_criticalT,
      ``GL3LLC.WittPolar.critical_close,
      ``GL3LLC.WittPolar.UnitRule.exponential,
      ``GL3LLC.WittPolar.UnitRule.trivial,
      ``GL3LLC.WittPolar.extend_add,
      ``GL3LLC.WittPolar.extend_last,
      ``GL3LLC.WittPolar.standard_extend_iff,
      ``GL3LLC.WittPolar.weight_extend,
      ``GL3LLC.WittPolar.fil_extend_iff,
      ``GL3LLC.WittPolar.D_extend,
      ``GL3LLC.WittLift.derivative_mul,
      ``GL3LLC.WittLift.deriv_residue_zero,
      ``GL3LLC.WittLift.map_derivative,
      ``GL3LLC.WittLift.red_derivation,
      ``GL3LLC.WittLift.red_lift,
      ``GL3LLC.WittLift.exists_inverse,
      ``GL3LLC.WittLift.exists_unit_lift,
      ``GL3LLC.WittLift.lift_order,
      ``GL3LLC.WittLift.ghost_deriv,
      ``GL3LLC.WittLift.ghost_from,
      ``GL3LLC.WittLift.residue_exp2,
      ``GL3LLC.Fourier.asChar_exp,
      ``GL3LLC.Fourier.asChar_neg,
      ``GL3LLC.Fourier.asChar_add,
      ``GL3LLC.Fourier.asChar_cube,
      ``GL3LLC.Fourier.asChar_unit,
      ``GL3LLC.Fourier.asChar_unit_exp,
      ``GL3LLC.Fourier.asChar_conductor,
      ``GL3LLC.Fourier.asChar_conductor_le,
      ``GL3LLC.Fourier.adapted_trivial,
      ``GL3LLC.Fourier.adapted_conductor_le,
      ``GL3LLC.Fourier.square_tame,
      ``GL3LLC.Fourier.product_conductor,
      ``GL3LLC.CubicParameter.agrees_trivial,
      ``GL3LLC.CubicParameter.model_trivial,
      ``GL3LLC.CubicParameter.model_conductor_le,
      ``GL3LLC.CubicParameter.fourier_conductor,
      ``GL3LLC.LaurentEmbedding.embed_X,
      ``GL3LLC.LaurentEmbedding.embed_order,
      ``GL3LLC.LaurentEmbedding.embed_leading,
      ``GL3LLC.LaurentEmbedding.embed_coeff,
      ``GL3LLC.LaurentEmbedding.embed_close,
      ``GL3LLC.LaurentEmbedding.embed_taylor,
      ``GL3LLC.WittPolar.RingFil.add,
      ``GL3LLC.WittPolar.RingFil.neg,
      ``GL3LLC.WittPolar.RingFil.map,
      ``GL3LLC.WittPolar.ringFil_map_iff,
      ``GL3LLC.WittPolar.Fil.add,
      ``GL3LLC.WittPolar.Fil.neg,
      ``GL3LLC.WittPolar.Fil.map,
      ``GL3LLC.WittPolar.truncate_teichmuller_mul_coeff,
      ``GL3LLC.WittPolar.relativeD_map,
      ``GL3LLC.WittPolar.relativeD_eq_D,
      ``GL3LLC.WittPolar.relativeD_add,
      ``GL3LLC.WittPolar.spike_eq_verschiebung,
      ``GL3LLC.WittPolar.spike_map,
      ``GL3LLC.WittPolar.spike_fil,
      ``GL3LLC.WittPolar.relativeD_spike,
      ``GL3LLC.WittPolar.relativeD_add_spike]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.WittPolar.character_spec,
      ``GL3LLC.WittPolar.ExpEvaluation.trivial,
      ``GL3LLC.WittPolar.unit_log,
      ``GL3LLC.WittPolar.tame_unit_log,
      ``GL3LLC.WittPolar.tame_unit_exp,
      ``GL3LLC.WittPolar.tame_conductor_eq]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.WittPolar.IsCharacter.unique,
      ``GL3LLC.WittPolar.character_truncate,
      ``GL3LLC.WittPolar.character_add,
      ``GL3LLC.WittPolar.character_sub,
      ``GL3LLC.WittPolar.character_add_coboundary,
      ``GL3LLC.WittPolar.character_extend]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.WittPolar.character_last,
      ``GL3LLC.WittPolar.character_exp2,
      ``GL3LLC.WittPolar.character_monomial,
      ``GL3LLC.WittPolar.character_uniformizer,
      ``GL3LLC.WittPolar.character_constant,
      ``GL3LLC.WittPolar.character_tame_part,
      ``GL3LLC.WittPolar.Fil.exp_evaluation,
      ``GL3LLC.WittPolar.Represents.exact,
      ``GL3LLC.WittPolar.Represents.weight_eq,
      ``GL3LLC.WittPolar.quadratic_unit,
      ``GL3LLC.WittPolar.differential_estimate,
      ``GL3LLC.WittPolar.critical_estimate,
      ``GL3LLC.WittPolar.Represents.unitRule]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.WittPolar.standard_separates,
      ``GL3LLC.WittPolar.standard_representative,
      ``GL3LLC.WittPolar.polar_decomposition,
      ``GL3LLC.WittPolar.critical_residual]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.WittPolar.critical_normalization,
      ``GL3LLC.Fourier.gamma_standard,
      ``GL3LLC.Fourier.represents_recover]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter], [
      ``GL3LLC.Fourier.kummer_eq,
      ``GL3LLC.Fourier.kummer_sq,
      ``GL3LLC.Fourier.kummer_tame,
      ``GL3LLC.Fourier.gamma_recover,
      ``GL3LLC.Fourier.recover_change,
      ``GL3LLC.Fourier.gamma_conductor,
      ``GL3LLC.Fourier.gamma_swan]),
    (foundations, [
      ``GL3LLC.CloseFields.Proximity.Layer.mul,
      ``GL3LLC.CloseFields.Proximity.Layer.lift,
      ``GL3LLC.CloseFields.Proximity.Layer.mem_iff,
      ``GL3LLC.CloseFields.Proximity.Layer.trace_phase,
      ``GL3LLC.CloseFields.Proximity.Layer.det_rel,
      ``GL3LLC.CloseFields.Proximity.Paired.total,
      ``GL3LLC.CloseFields.Proximity.Paired.mul,
      ``GL3LLC.CloseFields.Proximity.Paired.mem_U_iff,
      ``GL3LLC.CloseFields.Proximity.orderEquiv_apply,
      ``GL3LLC.CloseFields.Proximity.normalizerEquiv_apply,
      ``GL3LLC.CloseFields.Proximity.paired_scalar,
      ``GL3LLC.CloseFields.Proximity.paired_shift,
      ``GL3LLC.CloseFields.Proximity.barEquiv_apply,
      ``GL3LLC.CloseFields.Proximity.lastEquiv_apply,
      ``GL3LLC.CloseFields.Proximity.digit_transport,
      ``GL3LLC.CloseFields.Proximity.gradedChar_transport,
      ``GL3LLC.CloseFields.Proximity.regular_iff,
      ``GL3LLC.CloseFields.Proximity.regularClassEquiv_cls,
      ``GL3LLC.CloseFields.Proximity.paired_scalarAt,
      ``GL3LLC.CloseFields.Proximity.paired_action,
      ``GL3LLC.CloseFields.Proximity.exists_cosets,
      ``GL3LLC.CloseFields.Proximity.induction_traceTerm,
      ``GL3LLC.CloseFields.sharp_bounds,
      ``GL3LLC.CloseFields.GroupRelation.mapEquiv,
      ``GL3LLC.CloseFields.GroupRelation.quotEquiv,
      ``GL3LLC.FiniteIrreducible.push_apply,
      ``GL3LLC.FiniteIrreducible.regular_push_iff,
      ``GL3LLC.FiniteIrreducible.regularEquiv,
      ``GL3LLC.IwahoriInduction.traceTerm_congr,
      ``GL3LLC.IwahoriInduction.det_trivial,
      ``GL3LLC.IwahoriInduction.shell_dual,
      ``GL3LLC.IwahoriInduction.fourier_shift,
      ``GL3LLC.IwahoriInduction.fixed_dual,
      ``GL3LLC.IwahoriInduction.matrixCoeff_isCoefficient,
      ``GL3LLC.VectorInduction.twist_equiv,
      ``GL3LLC.VectorInduction.twist_induced,
      ``GL3LLC.VectorInduction.twistType_irreducible,
      ``GL3LLC.WittDifferential.D_add,
      ``GL3LLC.WittDifferential.truncatedD_apply,
      ``GL3LLC.WittDifferential.truncatedD_add,
      ``GL3LLC.WittDifferential.ghost_differential,
      ``GL3LLC.Fourier.laurentPsi_exp,
      ``GL3LLC.Fourier.laurentPsi_normalized,
      ``GL3LLC.Fourier.laurentPsi_teichmuller,
      ``GL3LLC.Fourier.laurentPsi_conductor,
      ``GL3LLC.Fourier.laurent_mem_lattice_iff,
      ``GL3LLC.Fourier.principalPower,
      ``GL3LLC.Fourier.r_coprime,
      ``GL3LLC.Fourier.r_prime_to_three,
      ``GL3LLC.Fourier.exists_tame_uniformizer,
      ``GL3LLC.Fourier.exists_uniformizer,
      ``GL3LLC.CloseFields.Proximity.paired_twisted_action]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalIntertwining.vector_compact_induction,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.CloseFields.Proximity.normalizedInductionEquiv,
      ``GL3LLC.CloseFields.Proximity.realize_normalized,
      ``GL3LLC.CloseFields.Proximity.twisted_inducing_type,
      ``GL3LLC.CloseFields.Proximity.twisted_type_transfer]),
    (foundations ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.CloseFields.Proximity.induction_central,
      ``GL3LLC.CloseFields.Proximity.induction_epsilon,
      ``GL3LLC.IwahoriInduction.central_trace,
      ``GL3LLC.IwahoriInduction.central_trace_quotient,
      ``GL3LLC.IwahoriInduction.central_coeff]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.CloseFields.Proximity.compactAuto_factors]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalIntertwining.vector_compact_induction,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.CloseFields.Proximity.normalized_factors,
      ``GL3LLC.CloseFields.Proximity.normalized_transport,
      ``GL3LLC.CloseFields.Proximity.finite_automorphic_transport,
      ``GL3LLC.CloseFields.Proximity.finite_type_transport]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.CloseFields.Proximity.unnormalize,
      ``GL3LLC.RankThree.AutoClass.large_twist_eps,
      ``GL3LLC.RankThree.AutoClass.prime_twist_swan,
      ``GL3LLC.RankThree.AutoClass.prime_normalize,
      ``GL3LLC.RankThree.AutoClass.prime_swan_unramified]),
    (foundations ++ [
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.CloseFields.Proximity.exists_transport]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.CloseFields.Proximity.match_of_transfer,
      ``GL3LLC.CloseFields.Proximity.inverse_match,
      ``GL3LLC.RankThree.large_twist_match]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.vary,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.LocalWeil.ClassicalRefinement.congruence,
      ``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.teichmuller_add_error_mem_lattice_three,
      ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three], [
      ``GL3LLC.CloseFields.Proximity.transported_match]),
    (foundations ++ [
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three], [
      ``GL3LLC.CloseFields.sharpProximity]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalIntertwining.vector_compact_induction,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.vary,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.LocalWeil.ClassicalRefinement.congruence,
      ``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.teichmuller_add_error_mem_lattice_three,
      ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three], [
      ``GL3LLC.CloseFields.small_conductor_comparison]),
    (foundations ++ [
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.IwahoriInduction.shell_primal,
      ``GL3LLC.IwahoriInduction.shallow_integral]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.AutoClass.prime_scalar]),
    (foundations ++ [
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.RankThree.WeilClass.large_twist_eps]),
    (foundations, [
      ``GL3LLC.IwahoriNormalizer.shift_charpoly_irreducible,
      ``GL3LLC.IwahoriNormalizer.shift_minpoly,
      ``GL3LLC.IwahoriNormalizer.shift_isField,
      ``GL3LLC.IwahoriNormalizer.shift_finrank,
      ``GL3LLC.IwahoriNormalizer.shift_norm,
      ``GL3LLC.IwahoriNormalizer.shift_local,
      ``GL3LLC.IwahoriNormalizer.fieldLayer_le_K,
      ``GL3LLC.IwahoriNormalizer.fieldLayer_index,
      ``GL3LLC.IwahoriNormalizer.fieldLayer_unit_index,
      ``GL3LLC.IwahoriNormalizer.regularChars_stable,
      ``GL3LLC.IwahoriNormalizer.regularClass_sum_squares,
      ``GL3LLC.IwahoriNormalizer.card_regularClass,
      ``GL3LLC.IwahoriNormalizer.inflate_irr,
      ``GL3LLC.IwahoriNormalizer.regular_vector_iff,
      ``GL3LLC.IwahoriNormalizer.intertwining_regular,
      ``GL3LLC.IwahoriNormalizer.induction_injective,
      ``GL3LLC.IwahoriNormalizer.induction_scalar,
      ``GL3LLC.IwahoriNormalizer.normal_fixed,
      ``GL3LLC.IwahoriNormalizer.scalar_on_type,
      ``GL3LLC.VectorInduction.transitivity_vector,
      ``GL3LLC.VectorInduction.finiteDimensional_intermediate,
      ``GL3LLC.VectorInduction.finrank_intermediate,
      ``GL3LLC.VectorInduction.intertwines_of_equiv,
      ``GL3LLC.VectorInduction.equiv_of_intertwines,
      ``GL3LLC.VectorInduction.irreducible_of_induced,
      ``GL3LLC.VectorInduction.irreducible_quotient,
      ``GL3LLC.VectorInduction.includeOne_comm,
      ``GL3LLC.FiniteIrreducible.Class.independent,
      ``GL3LLC.FiniteIrreducible.character_expansion,
      ``GL3LLC.FiniteIrreducible.regular_sum,
      ``GL3LLC.FiniteIrreducible.projector_trace,
      ``GL3LLC.FiniteIrreducible.regular_cls_iff,
      ``GL3LLC.FiniteIrreducible.regular_sum_squares,
      ``GL3LLC.FiniteIrreducible.regular_block_count,
      ``GL3LLC.CubicParameter.typeJ_index,
      ``GL3LLC.CloseFields.Proximity.restrict_apply,
      ``GL3LLC.CloseFields.Proximity.residueEquiv_apply,
      ``GL3LLC.CloseFields.Proximity.residueCard_eq,
      ``GL3LLC.CloseFields.Proximity.compatible_restrict,
      ``GL3LLC.CloseFields.Proximity.compatibleAdd_restrict,
      ``GL3LLC.CloseFields.Proximity.Entry.lift,
      ``GL3LLC.CloseFields.Proximity.Entry.mem_iff,
      ``GL3LLC.CloseFields.Proximity.Entry.difference,
      ``GL3LLC.CloseFields.Proximity.Entry.unit_coeff,
      ``GL3LLC.AutomorphicCubic.large_twist_depth,
      ``GL3LLC.AutomorphicCubic.large_character_value,
      ``GL3LLC.AutomorphicCubic.large_norm_value]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.vector_compact_induction], [
      ``GL3LLC.IwahoriNormalizer.regular_supercuspidal]),
    (foundations ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.IwahoriNormalizer.induction_swan,
      ``GL3LLC.AutomorphicCubic.large_twist_value]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.IwahoriNormalizer.exists_intermediate,
      ``GL3LLC.IwahoriNormalizer.exists_regular_type]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.vector_compact_induction,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.IwahoriNormalizer.regularInduction_iff,
      ``GL3LLC.IwahoriNormalizer.regularInduction_injective]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalIntertwining.vector_compact_induction,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.IwahoriNormalizer.regularInduction_fiber,
      ``GL3LLC.IwahoriNormalizer.regularEquiv,
      ``GL3LLC.IwahoriNormalizer.regular_dimension,
      ``GL3LLC.IwahoriNormalizer.regular_card,
      ``GL3LLC.IwahoriNormalizer.automorphic_normalized_count]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.type_space], [
      ``GL3LLC.CubicParameter.type_dim,
      ``GL3LLC.CubicParameter.type_dim_product]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalIntertwining.vector_compact_induction,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.mixed_normalizedWeil_count]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalIntertwining.vector_compact_induction,
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.equal_normalizedWeil_count,
      ``GL3LLC.RankThree.weil_normalized_count]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalIntertwining.vector_compact_induction,
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.weil_orbit_count]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.CubicParameter.large_automorphic_at]),
    (foundations, [
      ``GL3LLC.IwahoriNormalizer.HasShift.mul,
      ``GL3LLC.IwahoriNormalizer.HasShift.zpow,
      ``GL3LLC.IwahoriNormalizer.HasShift.order,
      ``GL3LLC.IwahoriNormalizer.HasShift.conj_U,
      ``GL3LLC.IwahoriNormalizer.shift_layer,
      ``GL3LLC.IwahoriNormalizer.shift_cube,
      ``GL3LLC.IwahoriNormalizer.normal_form,
      ``GL3LLC.IwahoriNormalizer.normal_form_unique,
      ``GL3LLC.IwahoriNormalizer.index_U,
      ``GL3LLC.IwahoriNormalizer.index_I_one,
      ``GL3LLC.IwahoriNormalizer.index_step,
      ``GL3LLC.IwahoriNormalizer.degreeMod_surjective,
      ``GL3LLC.IwahoriNormalizer.denominator_I,
      ``GL3LLC.IwahoriNormalizer.card_Kbar,
      ``GL3LLC.IwahoriNormalizer.finite_Kbar,
      ``GL3LLC.IwahoriNormalizer.card_Hbar,
      ``GL3LLC.IwahoriNormalizer.projectU_ker,
      ``GL3LLC.IwahoriNormalizer.digitHom_spec,
      ``GL3LLC.IwahoriNormalizer.digitHom_ker,
      ``GL3LLC.IwahoriNormalizer.digitHom_surjective,
      ``GL3LLC.IwahoriNormalizer.digitHom_conj_K,
      ``GL3LLC.IwahoriNormalizer.bruhat_U,
      ``GL3LLC.IwahoriNormalizer.monomial_mem_K,
      ``GL3LLC.IwahoriNormalizer.mem_K_iff_normalizes,
      ``GL3LLC.IwahoriNormalizer.isOpen_K,
      ``GL3LLC.IwahoriNormalizer.compact_mod_center_K,
      ``GL3LLC.IwahoriNormalizer.barDigit,
      ``GL3LLC.IwahoriNormalizer.barChar_apply,
      ``GL3LLC.IwahoriNormalizer.card_regularChars,
      ``GL3LLC.IwahoriNormalizer.regularChars_eq,
      ``GL3LLC.IwahoriNormalizer.gradedChar_on_entries,
      ``GL3LLC.IwahoriNormalizer.regular_mem_K,
      ``GL3LLC.IwahoriNormalizer.gradedChar_trace,
      ``GL3LLC.IwahoriNormalizer.regular_coset_shift,
      ``GL3LLC.IwahoriNormalizer.shift_regular,
      ``GL3LLC.IwahoriFixedEquality.eigenfunctional,
      ``GL3LLC.IwahoriFixedEquality.exists_coefficient,
      ``GL3LLC.ExactUnitCharacters.card,
      ``GL3LLC.ExactUnitCharacters.restrictEquiv,
      ``GL3LLC.ExactUnitCharacters.card_normalized,
      ``GL3LLC.ExactUnitCharacters.restrict_eq_iff_norm_twist,
      ``GL3LLC.BoundedUnitCharacters.card,
      ``GL3LLC.BoundedUnitCharacters.extend]),
    (foundations ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.IwahoriNormalizer.swan_of_regular,
      ``GL3LLC.IwahoriFixedEquality.swan_of_phase,
      ``GL3LLC.IwahoriFixedEquality.swan_eq]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.RankThree.normalizedWeil_card_orbits,
      ``GL3LLC.RankThree.WeilClass.normalizedOrbit_card,
      ``GL3LLC.RankThree.WeilClass.unramified_twist_injective,
      ``GL3LLC.RankThree.normalizedWeilEquivOrbits]),
    (foundations, [
      ``GL3LLC.Full.borel_det,
      ``GL3LLC.Full.upper21_det,
      ``GL3LLC.Full.upper12_det,
      ``GL3LLC.Full.borel_scalar,
      ``GL3LLC.Full.upper21_scalar,
      ``GL3LLC.Full.upper12_scalar,
      ``GL3LLC.Full.halfBorel_scalar,
      ``GL3LLC.Full.half21_scalar,
      ``GL3LLC.Full.half12_scalar,
      ``GL3LLC.Full.IndQuotient.scalar,
      ``GL3LLC.Full.IndQuotient.twist,
      ``GL3LLC.Full.indTwistEquiv_apply,
      ``GL3LLC.Full.indTwistEquiv_translate,
      ``GL3LLC.Full.chars_scalar,
      ``GL3LLC.Full.chars_twist,
      ``GL3LLC.Full.pair21_scalar,
      ``GL3LLC.Full.pair12_scalar,
      ``GL3LLC.Full.pair21_twist,
      ``GL3LLC.Full.pair12_twist,
      ``GL3LLC.Full.stTwo_scalar,
      ``GL3LLC.Full.IsSteinberg.scalar,
      ``GL3LLC.Full.QuotientOf.twist,
      ``GL3LLC.Full.Steinberg.mem_parabolic,
      ``GL3LLC.Full.Steinberg.borel_le_parabolic,
      ``GL3LLC.Full.Steinberg.relations_two,
      ``GL3LLC.Full.Steinberg.relations_three,
      ``GL3LLC.Full.Steinberg.relations_stable,
      ``GL3LLC.Full.Steinberg.rep_mk,
      ``GL3LLC.Full.Steinberg.smooth,
      ``GL3LLC.Full.Steinberg.scalar,
      ``GL3LLC.Full.Steinberg.smooth_two,
      ``GL3LLC.Full.Steinberg.smooth_three]),
    (foundations ++ [
      ``GL3LLC.Full.classification], [
      ``GL3LLC.Full.quotient_iff,
      ``GL3LLC.Full.quotient_spec,
      ``GL3LLC.Full.quotient_unique,
      ``GL3LLC.Full.J_single]),
    (foundations ++ [
      ``GL3LLC.Full.IrrClass.admissible,
      ``GL3LLC.Full.IrrClass.standardEpsilon,
      ``GL3LLC.Full.IrrClass.standardL,
      ``GL3LLC.Full.classification,
      ``GL3LLC.Full.jacquet,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.Full.J_factors]),
    (supercuspidalInputs ++ [
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart], [
      ``GL3LLC.Full.segmentMap_scalar,
      ``GL3LLC.Full.ABlock.exists_scalar,
      ``GL3LLC.Full.ABlock.omega_spec,
      ``GL3LLC.Full.omega_line,
      ``GL3LLC.Full.segmentMap_omega,
      ``GL3LLC.Full.segmentMap_standardL,
      ``GL3LLC.Full.matchData_omega,
      ``GL3LLC.Full.matchData_standardL,
      ``GL3LLC.Full.QuotientOf.scalar]),
    (supercuspidalInputs ++ [
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart], [
      ``GL3LLC.Full.segmentMap_eps,
      ``GL3LLC.Full.matchData_eps]),
    (supercuspidalInputs ++ [
      ``GL3LLC.Full.classification,
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart], [
      ``GL3LLC.Full.J_scalar,
      ``GL3LLC.Full.J_twist]),
    (supercuspidalInputs ++ [
      ``GL3LLC.Full.block_theorem,
      ``GL3LLC.Full.classification,
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart], [
      ``GL3LLC.Full.prescribed_iff,
      ``GL3LLC.Full.LL_prescribed,
      ``GL3LLC.Full.LL_irreducible,
      ``GL3LLC.Full.LL_supercuspidal_iff,
      ``GL3LLC.Full.LL_scalar,
      ``GL3LLC.Full.LL_twist,
      ``GL3LLC.Full.LL_cuspidal_iff,
      ``GL3LLC.Full.LL_nonsupercuspidal]),
    (supercuspidalInputs ++ [
      ``GL3LLC.Full.IrrClass.admissible,
      ``GL3LLC.Full.block_theorem,
      ``GL3LLC.Full.classification,
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart], [
      ``GL3LLC.Full.LL_admissible]),
    (supercuspidalInputs ++ [
      ``GL3LLC.Full.IrrClass.admissible,
      ``GL3LLC.Full.IrrClass.standardEpsilon,
      ``GL3LLC.Full.IrrClass.standardL,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.Full.block_theorem,
      ``GL3LLC.Full.classification,
      ``GL3LLC.Full.jacquet,
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart], [
      ``GL3LLC.Full.LL_factors,
      ``GL3LLC.Full.LL_twisted_factors,
      ``GL3LLC.Full.full_GL3_correspondence]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Full.degree_mul,
      ``GL3LLC.Full.Parameter.Isomorphic.standardL_eq,
      ``GL3LLC.Full.Parameter.Isomorphic.correction_eq,
      ``GL3LLC.Full.Parameter.Split.dim_eq,
      ``GL3LLC.Full.Parameter.Split.standardL_eq,
      ``GL3LLC.Full.Parameter.Split.correction_eq]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Full.degree_zero_iff,
      ``GL3LLC.Full.ofThree_dim,
      ``GL3LLC.Full.ofThree_det,
      ``GL3LLC.Full.ofThree_standardL,
      ``GL3LLC.Full.ofThree_twist,
      ``GL3LLC.Full.ofTwo_dim,
      ``GL3LLC.Full.ofTwo_det,
      ``GL3LLC.Full.ofTwo_standardL,
      ``GL3LLC.Full.ofTwo_twist,
      ``GL3LLC.Full.plain_standardL,
      ``GL3LLC.Full.plain_iso,
      ``GL3LLC.Full.plain_twist,
      ``GL3LLC.Full.special_N_zero_iff,
      ``GL3LLC.Full.special_dim,
      ``GL3LLC.Full.special_det,
      ``GL3LLC.Full.special_twist,
      ``GL3LLC.Full.special_fixed,
      ``GL3LLC.Full.special_no_fixed,
      ``GL3LLC.Full.special_standardL,
      ``GL3LLC.Full.special_correction,
      ``GL3LLC.Full.Decomposes.dim,
      ``GL3LLC.Full.Decomposes.twist,
      ``GL3LLC.Full.Decomposes.det,
      ``GL3LLC.Full.Decomposes.standardL,
      ``GL3LLC.Full.WBlock.dim_parameter,
      ``GL3LLC.Full.WBlock.twist_parameter]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Full.geometric_exists,
      ``GL3LLC.Full.Parameter.Isomorphic.det_eq,
      ``GL3LLC.Full.Parameter.Isomorphic.twist,
      ``GL3LLC.Full.Parameter.Split.twist,
      ``GL3LLC.Full.Parameter.Split.det_eq,
      ``GL3LLC.RankTwo.WeilClass.twist_twist,
      ``GL3LLC.RankTwo.WeilClass.det_twist,
      ``GL3LLC.RankTwo.WeilClass.standardL_twist]),
    (foundations, [
      ``GL3LLC.Full.ofSuper_twist,
      ``GL3LLC.Full.ofSuper_scalar,
      ``GL3LLC.Full.mem_range_ofSuper_iff,
      ``GL3LLC.Full.weight_sum,
      ``GL3LLC.Full.weight_sum_initial,
      ``GL3LLC.Full.weight_prod,
      ``GL3LLC.Full.correction_prod,
      ``GL3LLC.Full.chainMultiplicity_eq,
      ``GL3LLC.Full.chains_equiv_of_rank_eq,
      ``GL3LLC.Full.specialShift_nil,
      ``GL3LLC.Full.characterEps_eq,
      ``GL3LLC.Full.segmentEps_zero,
      ``GL3LLC.Full.possible_sizes,
      ``GL3LLC.Full.exists_ordered,
      ``GL3LLC.Full.Ordered.twist,
      ``GL3LLC.Full.IrrClass.twist_twist,
      ``GL3LLC.Full.IrrClass.twist_one,
      ``GL3LLC.Full.IrrClass.scalar_twist,
      ``GL3LLC.Full.IrrClass.cuspidal_twist,
      ``GL3LLC.Full.ABlock.Scalar.unique,
      ``GL3LLC.Full.ABlock.Scalar.twist,
      ``GL3LLC.Full.ABlock.Scalar.omega_eq,
      ``GL3LLC.Full.ABlock.Scalar.exponent_twist,
      ``GL3LLC.Full.Blocks.equiv_single,
      ``GL3LLC.Full.Blocks.shapes,
      ``GL3LLC.Full.Blocks.not_mem_range_single_iff,
      ``GL3LLC.Full.Blocks.single_injective,
      ``GL3LLC.RankTwo.AutoClass.twist_twist,
      ``GL3LLC.RankTwo.AutoClass.scalar_twist]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Full.ofThree_eps,
      ``GL3LLC.Full.ofTwo_eps]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Full.plain_eps]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Full.semisimple_of_irreducible]),
    (foundations ++ [
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Full.special_eps]),
    (foundations ++ [
      ``GL3LLC.Full.block_theorem,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Full.blocks_spec,
      ``GL3LLC.Full.blocks_twist,
      ``GL3LLC.Full.blocks_det,
      ``GL3LLC.Full.blocks_standardL,
      ``GL3LLC.Full.blocks_irreducible]),
    (foundations ++ [
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.Full.block_theorem,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Full.blocks_eps]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Full.Parameter.Isomorphic.eps_eq]),
    (foundations ++ [
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Full.Parameter.Split.eps_eq]),
    (foundations ++ [
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Full.Decomposes.eps]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart], [
      ``GL3LLC.RankTwo.ll_spec,
      ``GL3LLC.RankTwo.twisted_factors]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.Full.ll₃_spec,
      ``GL3LLC.Full.ll₃_match,
      ``GL3LLC.Full.ll₃_scalar,
      ``GL3LLC.Full.ll₃_twist,
      ``GL3LLC.Full.ll₃_eps]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth] ++ [
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart], [
      ``GL3LLC.Full.segmentMap_twist,
      ``GL3LLC.Full.matchData_val,
      ``GL3LLC.Full.matchData_twist]),
    (foundations, [
      ``GL3LLC.CloseFields.triple_rep,
      ``GL3LLC.CloseFields.triple_smul,
      ``GL3LLC.CloseFields.tripleEpsilon_rep,
      ``GL3LLC.CloseFields.tripleEpsilon_point,
      ``GL3LLC.CloseFields.tripleFrame_apply,
      ``GL3LLC.CloseFields.tripleFrame_reduce,
      ``GL3LLC.CloseFields.tripleEpsilon_frame,
      ``GL3LLC.CloseFields.laurentIntegers_coe,
      ``GL3LLC.CloseFields.laurentUniformizer_ord,
      ``GL3LLC.CloseFields.laurentResidue_apply,
      ``GL3LLC.CloseFields.laurent_teichmuller,
      ``GL3LLC.CloseFields.laurentTrunc_mk,
      ``GL3LLC.CloseFields.Proximity.moduleIso_symm,
      ``GL3LLC.CloseFields.Proximity.moduleIso_frame,
      ``GL3LLC.CloseFields.Proximity.moduleIso_point,
      ``GL3LLC.CloseFields.Proximity.moduleIso_smul,
      ``GL3LLC.CloseFields.Proximity.moduleIso_mul,
      ``GL3LLC.CloseFields.Proximity.epsilon_moduleIso,
      ``GL3LLC.CloseFields.Proximity.moduleIso_unique]),
    (foundations ++ [
      ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three], [
      ``GL3LLC.CloseFields.laurentProximity_left,
      ``GL3LLC.CloseFields.laurentProximity_right,
      ``GL3LLC.CloseFields.laurentProximity_uniformizer,
      ``GL3LLC.CloseFields.laurentProximity_teichmuller]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.Correspondence.match_iff,
      ``GL3LLC.RankThree.Correspondence.untwist_iff,
      ``GL3LLC.RankThree.Correspondence.untwist_independent]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.Correspondence.cubic,
      ``GL3LLC.RankThree.Correspondence.cubic_untwist,
      ``GL3LLC.RankThree.Correspondence.cubic_independent]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.Correspondence.essentially_tame]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.Correspondence.prime_to_three]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.induction_parametrization,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.Correspondence.rectified_pair]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.Correspondence.unramified_cubic,
      ``GL3LLC.RankThree.Correspondence.unramified_orbit]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.Correspondence.lower]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.Correspondence.mixed_minimal]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.RankThree.Correspondence.mixed_untwist]),
    (foundations, [
      ``GL3LLC.CloseFields.reduce_surjective,
      ``GL3LLC.CloseFields.reduce_eq_iff,
      ``GL3LLC.CloseFields.ord_one_iff_reduction_powers,
      ``GL3LLC.CloseFields.ord_one_of_matching_reduction,
      ``GL3LLC.CloseFields.exists_proximity,
      ``GL3LLC.CloseFields.residue_three,
      ``GL3LLC.CloseFields.Proximity.rel_symm_iff,
      ``GL3LLC.CloseFields.Proximity.rel_uniformizer,
      ``GL3LLC.CloseFields.Proximity.exists_compatibleAdd,
      ``GL3LLC.CloseFields.Proximity.CompatibleAdd.shift,
      ``GL3LLC.CloseFields.Proximity.exists_rel,
      ``GL3LLC.CloseFields.Proximity.exists_compatible,
      ``GL3LLC.CloseFields.Proximity.compatible_unique,
      ``GL3LLC.CloseFields.Proximity.compatible_conductor,
      ``GL3LLC.CloseFields.Proximity.rel_mem_iff,
      ``GL3LLC.CloseFields.Proximity.rel_ord,
      ``GL3LLC.CloseFields.Proximity.rel_one,
      ``GL3LLC.CloseFields.Proximity.rel_mul,
      ``GL3LLC.CloseFields.Proximity.lattice_iff,
      ``GL3LLC.CloseFields.Proximity.unit_iff,
      ``GL3LLC.RankThree.AutoClass.scalar_iff_scalarAt]),
    (foundations ++ [
      ``GL3LLC.CloseFields.approximation], [
      ``GL3LLC.CloseFields.exists_pointed_approximation]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.CloseFields.finite_counts]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.CloseFields.deligne], [
      ``GL3LLC.CloseFields.Proximity.normalizedWeil]),
    (foundations ++ [
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.CloseFields.Proximity.normalizedAuto]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.CloseFields.Proximity.pullback]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.match_iff_forall_bounded,
      ``GL3LLC.RankThree.BoundedMatch.swan,
      ``GL3LLC.RankThree.BoundedMatch.mono,
      ``GL3LLC.RankThree.match_of_bounded,
      ``GL3LLC.RankThree.match_of_bounded_twists]),
    (weilInputs ++ inertiaInputs, [
      ``GL3LLC.RankThree.WeilClass.swan_unramified_twist]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.RankThree.equal_bounded,
      ``GL3LLC.RankThree.equal_positive,
      ``GL3LLC.RankThree.equal_supercuspidal]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.RankThree.supercuspidal]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.LocalWeil.open_normal_field], [
      ``GL3LLC.LocalWeil.exists_galois_inflation,
      ``GL3LLC.RankThree.NormalizedWeil.galois]),
    (foundations, [
      ``GL3LLC.CubicResidueData.exists_normalized_psi,
      ``GL3LLC.CubicResidueData.exists_conductor_neg_one,
      ``GL3LLC.CubicResidueData.exists_with_residue,
      ``GL3LLC.AdditiveScale.transitive,
      ``GL3LLC.RankThree.scaled_rank_three]),
    (weilInputs ++ inertiaInputs, [
      ``GL3LLC.RankThree.Weil.finite_of_normalized,
      ``GL3LLC.RankThree.WeilClass.finite_of_normalized,
      ``GL3LLC.RankThree.NormalizedWeil.finite_image,
      ``GL3LLC.RankThree.WeilClass.exponent_eq_iff,
      ``GL3LLC.RankThree.normalizedWeilEquiv]),
    (foundations ++ [
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.division_normalized]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.mixed_finite_counts]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.mixed_prime_correspondence]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.RankThree.mixed_correspondence]),
    (foundations ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.AutoClass.epsilon_normalized]),
    (foundations ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.Auto.standardEpsilon_cls,
      ``GL3LLC.RankThree.AutoClass.epsilon_scale]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.LocalWeil.central_additive_scale], [
      ``GL3LLC.RankThree.WeilClass.epsilon_scale]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.standardMatch_iff,
      ``GL3LLC.RankThree.Correspondence.twisted_swan]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.StandardMatch.change,
      ``GL3LLC.RankThree.additive_independence,
      ``GL3LLC.RankThree.correspondence_of_graph]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.Correspondence.twisted_factors]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.RankThree.mixed_supercuspidal]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.tame_supercuspidal]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.RankThree.characteristic_zero_supercuspidal,
      ``GL3LLC.RankThree.supercuspidal_of_ne_three]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.LocalWeil.recMap_conjugation], [
      ``GL3LLC.LocalWeil.regular_iff_ne_compNorm,
      ``GL3LLC.LocalWeil.regular_standardL,
      ``GL3LLC.RankThree.induction_cls_eq_iff,
      ``GL3LLC.RankThree.weilEquiv,
      ``GL3LLC.RankThree.weilEquiv_orbit,
      ``GL3LLC.RankThree.unramified_admissible_iff]),
    (foundations, [
      ``GL3LLC.LocalWeil.exists_unramified_value,
      ``GL3LLC.LocalWeil.standardL_eq_of_inertia,
      ``GL3LLC.LocalWeil.standardL_eq_one,
      ``GL3LLC.LocalWeil.lineL_eq_one,
      ``GL3LLC.LocalWeil.lineL_uniformizer,
      ``GL3LLC.LocalWeil.regular_lineL,
      ``GL3LLC.RankThree.orbit_eq_iff,
      ``GL3LLC.RankThree.orbit_surjective,
      ``GL3LLC.RankThree.essentiallyTame_three,
      ``GL3LLC.RankThree.essentiallyTame_iff,
      ``GL3LLC.RankThree.tameAutoEquiv,
      ``GL3LLC.RankThree.tameWeilEquiv,
      ``GL3LLC.RankThree.Auto.cls_twist,
      ``GL3LLC.RankThree.Auto.scalar_iso,
      ``GL3LLC.RankThree.Auto.scalar_cls,
      ``GL3LLC.RankThree.Weil.standardL_eq_one,
      ``GL3LLC.RankThree.Weil.standardL_cls,
      ``GL3LLC.RankThree.AutoClass.twist_twist,
      ``GL3LLC.RankThree.AutoClass.twist_one,
      ``GL3LLC.RankThree.AutoClass.number_twist,
      ``GL3LLC.RankThree.AutoClass.twist_cancel,
      ``GL3LLC.RankThree.AutoClass.twist_cancel_left,
      ``GL3LLC.RankThree.AutoClass.twist_inj,
      ``GL3LLC.RankThree.AutoClass.scalar_twist,
      ``GL3LLC.RankThree.AutoClass.scalar_unique,
      ``GL3LLC.RankThree.Pair.intermediate,
      ``GL3LLC.RankThree.Pair.unramified_or_totally_ramified,
      ``GL3LLC.RankThree.Pair.cls_eq_iff,
      ``GL3LLC.RankThree.Pair.cls_surjective]),
    (weilInputs ++ inertiaInputs, [
      ``GL3LLC.LocalWeil.artin_unramified_twist,
      ``GL3LLC.LocalWeil.normalizing_twist,
      ``GL3LLC.RankThree.allWeilEquiv,
      ``GL3LLC.RankThree.Weil.cls_twist,
      ``GL3LLC.RankThree.Weil.det_spec,
      ``GL3LLC.RankThree.Weil.det_iso,
      ``GL3LLC.RankThree.Weil.det_cls,
      ``GL3LLC.RankThree.Weil.eps_cls,
      ``GL3LLC.RankThree.Weil.swan_cls,
      ``GL3LLC.RankThree.Weil.standardL_twist,
      ``GL3LLC.RankThree.WeilClass.twist_twist,
      ``GL3LLC.RankThree.WeilClass.twist_one,
      ``GL3LLC.RankThree.WeilClass.number_twist,
      ``GL3LLC.RankThree.WeilClass.twist_cancel,
      ``GL3LLC.RankThree.WeilClass.twist_cancel_left,
      ``GL3LLC.RankThree.WeilClass.twist_inj,
      ``GL3LLC.RankThree.WeilClass.det_twist,
      ``GL3LLC.RankThree.WeilClass.number_dvd_three,
      ``GL3LLC.RankThree.WeilClass.tame,
      ``GL3LLC.RankThree.WeilClass.normalize,
      ``GL3LLC.RankThree.WeilClass.standardL_twist]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.match_twist_iff,
      ``GL3LLC.RankThree.Match.twist,
      ``GL3LLC.RankThree.Match.eps,
      ``GL3LLC.RankThree.Match.swan,
      ``GL3LLC.RankThree.Match.twisted_swan,
      ``GL3LLC.RankThree.Match.det_eq_one_iff]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.match_cls]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.mixed_prime]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.RankThree.mixed_ramified]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.normalized_correspondence,
      ``GL3LLC.RankThree.prime_correspondence,
      ``GL3LLC.RankThree.Match.unique_auto]),
    (foundations ++ [
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.allAutoEquiv,
      ``GL3LLC.RankThree.AutoClass.number_dvd_three,
      ``GL3LLC.RankThree.AutoClass.tame]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one], [
      ``GL3LLC.RankThree.standardL_twist]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.induction_parametrization], [
      ``GL3LLC.RankThree.pairTameWeilEquiv,
      ``GL3LLC.RankThree.pairTameWeilEquiv_cls,
      ``GL3LLC.RankThree.pairWeilEquiv,
      ``GL3LLC.RankThree.pairWeilEquiv_cls]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.induction_parametrization,
      ``GL3LLC.RankThree.BH.naive], [
      ``GL3LLC.RankThree.pairTameAutoEquiv,
      ``GL3LLC.RankThree.pairTameAutoEquiv_cls]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.induction_parametrization,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar], [
      ``GL3LLC.RankThree.pairTameAutoEquiv_scalar]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.induction_parametrization,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.pairAutoEquiv,
      ``GL3LLC.RankThree.pairAutoEquiv_cls]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.induction_parametrization,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.pairAutoEquiv_scalar]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.tame_matching]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.tame_match_iff]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.prime_to_three_supercuspidal]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar], [
      ``GL3LLC.RankThree.unramified_naive]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.RankThree.BH.naive], [
      ``GL3LLC.RankThree.autoEquiv]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive], [
      ``GL3LLC.RankThree.autoEquiv_orbit]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.unramified_cubic_pairing]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.unramified_all_twists]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.unramified_graph]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.unramified_unique,
      ``GL3LLC.RankThree.correspondence_of_counts]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic] ++ [
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth], [
      ``GL3LLC.RankThree.mixed_existence]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.Match.unramified_iff]),
    (foundations ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.Auto.eps_cls,
      ``GL3LLC.RankThree.Auto.swan_cls]),
    (foundations ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.AutoClass.lower]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.RankThree.AutoClass.three_dvd_swan,
      ``GL3LLC.RankThree.WeilClass.three_dvd_swan]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection], [
      ``GL3LLC.RankThree.WeilClass.lower]),
    (weilInputs ++ inertiaInputs ++ [
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar], [
      ``GL3LLC.RankThree.Pair.rectifier]),
    (foundations, [
      ``GL3LLC.CyclicLoweringLayer.norm_layer,
      ``GL3LLC.CyclicLoweringLayer.cancel,
      ``GL3LLC.CyclicLoweringLayer.unique,
      ``GL3LLC.CyclicLoweringLayer.transfer,
      ``GL3LLC.TameLoweringLayer.scalar_mem,
      ``GL3LLC.TameLoweringLayer.norm_product,
      ``GL3LLC.TameLoweringLayer.norm_mem,
      ``GL3LLC.TameLoweringLayer.descend,
      ``GL3LLC.SelfTwist.of_projective_center,
      ``GL3LLC.SelfTwist.exists_of_pgroup,
      ``GL3LLC.SelfTwist.scalar_of_conjugation,
      ``GL3LLC.SelfTwist.of_stable_line,
      ``GL3LLC.SelfTwist.extend_on_range,
      ``GL3LLC.SelfTwist.extend_subgroup,
      ``GL3LLC.SelfTwist.extend_fixed,
      ``GL3LLC.SelfTwist.conjugationAction_apply,
      ``GL3LLC.SelfTwist.conjugationAction_eigen,
      ``GL3LLC.SelfTwist.conjugationAction_trivial,
      ``GL3LLC.SelfTwist.conjugationAction_inner,
      ``GL3LLC.TameSmallAction.exists_fixed,
      ``GL3LLC.TameSmallAction.index_two_power,
      ``GL3LLC.MonomialInduction.Frame.induced_of_selfTwist,
      ``GL3LLC.MonomialInduction.Frame.eigenvector_scalar,
      ``GL3LLC.MonomialInduction.Frame.stabilizes_of_invariant,
      ``GL3LLC.MonomialInduction.Frame.exists_translate_coord,
      ``GL3LLC.LocalWeil.wild_iso,
      ``GL3LLC.LocalWeil.cyclic_lower_break,
      ``GL3LLC.LocalWeil.wildMap_injective,
      ``GL3LLC.LocalWeil.wildMap_normal,
      ``GL3LLC.LocalWeil.selfTwist_index,
      ``GL3LLC.LocalWeil.unramified_trace_conductor,
      ``GL3LLC.LocalWeil.power_residueDegree,
      ``GL3LLC.LocalWeil.unramifiedTwists_iso,
      ``GL3LLC.LocalWeil.unramifiedTwists_twist,
      ``GL3LLC.LocalWeil.irreducible_iso,
      ``GL3LLC.LocalWeil.pull_compNorm,
      ``GL3LLC.LocalWeil.regular_mul_compNorm_iff,
      ``GL3LLC.LocalWeil.unramified_rectifier,
      ``GL3LLC.LocalWeil.regular_conductor_pos,
      ``GL3LLC.LocalWeil.regular_ne_compNorm,
      ``GL3LLC.RankThree.Auto.cls_eq_iff,
      ``GL3LLC.RankThree.Auto.cls_surjective,
      ``GL3LLC.RankThree.Auto.twists_eq,
      ``GL3LLC.RankThree.Auto.number_eq,
      ``GL3LLC.RankThree.Auto.number_cls,
      ``GL3LLC.RankThree.Weil.cls_eq_iff,
      ``GL3LLC.RankThree.Weil.cls_surjective,
      ``GL3LLC.RankThree.Weil.number_eq,
      ``GL3LLC.RankThree.Weil.number_cls]),
    (foundations ++ [``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.LocalWeil.unramifiedTwists_dvd_three,
      ``GL3LLC.LocalWeil.unramifiedTwists_three]),
    (weilInputs ++ inertiaInputs ++ [``GL3LLC.LocalWeil.recMap_conjugation], [
      ``GL3LLC.LocalWeil.recMap_mem_unitGroup_of_mem_inertia,
      ``GL3LLC.LocalWeil.exists_noninvariant_unit_of_wild_induced,
      ``GL3LLC.LocalWeil.break_lt_swan_of_wild_induced,
      ``GL3LLC.LocalWeil.twist_artin_induced,
      ``GL3LLC.LocalWeil.induced_of_selfTwist,
      ``GL3LLC.LocalWeil.inertia_fixes_teichmuller,
      ``GL3LLC.LocalWeil.projection_mem_lower_zero,
      ``GL3LLC.LocalWeil.cubic_ramified_of_inertia,
      ``GL3LLC.LocalWeil.mem_inertia_iff_recMap_mem_unitGroup,
      ``GL3LLC.LocalWeil.cubic_unramified_of_inertia,
      ``GL3LLC.LocalWeil.mem_unramifiedTwists,
      ``GL3LLC.LocalWeil.exists_unramified_cube,
      ``GL3LLC.LocalWeil.unramified_cube_inclusion,
      ``GL3LLC.LocalWeil.unramifiedTwists_induced,
      ``GL3LLC.LocalWeil.permuted_of_induced,
      ``GL3LLC.LocalWeil.regular_of_irreducible_induced,
      ``GL3LLC.LocalWeil.irreducible_induced_iff,
      ``GL3LLC.LocalWeil.induced_iso_iff_of_galois,
      ``GL3LLC.LocalWeil.induced_iso_iff,
      ``GL3LLC.LocalWeil.cyclic_cubic_lambda,
      ``GL3LLC.LocalWeil.unramified_cubic_epsilon,
      ``GL3LLC.LocalWeil.unramified_cubic_swan,
      ``GL3LLC.LocalWeil.artinConductor_iso,
      ``GL3LLC.LocalWeil.swan_iso,
      ``GL3LLC.LocalWeil.unramified_orbit]),
    (weilInputs ++ inertiaInputs ++ [``GL3LLC.LocalWeil.recMap_conjugation, ``GL3LLC.LocalWeil.vector_induction], [
      ``GL3LLC.LocalWeil.twist_artin_pull]),
    (weilInputs ++ inertiaInputs ++ [``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.open_normal_field, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.LocalWeil.recMap_conjugation, ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.DeligneHenniart.tame_tensor], [
      ``GL3LLC.LocalWeil.cyclic_restriction_conductor,
      ``GL3LLC.LocalWeil.cyclic_lower_swan,
      ``GL3LLC.LocalWeil.cyclic_lowering,
      ``GL3LLC.LocalWeil.wild_power_small,
      ``GL3LLC.LocalWeil.mem_wild_of_power_small,
      ``GL3LLC.LocalWeil.small_of_inclusion,
      ``GL3LLC.LocalWeil.inclusion_mem_wild_iff,
      ``GL3LLC.LocalWeil.wildMap_le_inclusion,
      ``GL3LLC.LocalWeil.wildMap_lift,
      ``GL3LLC.LocalWeil.wildMap_range_eq,
      ``GL3LLC.LocalWeil.exists_inclusion,
      ``GL3LLC.LocalWeil.selfTwist_field,
      ``GL3LLC.LocalWeil.tame_fixed_subgroup,
      ``GL3LLC.LocalWeil.tame_fixed_field,
      ``GL3LLC.LocalWeil.wild_restrict,
      ``GL3LLC.LocalWeil.wild_twists_card,
      ``GL3LLC.LocalWeil.tame_selfTwist,
      ``GL3LLC.LocalWeil.wild_rank_one,
      ``GL3LLC.LocalWeil.wild_cyclic_conductor,
      ``GL3LLC.LocalWeil.wild_lowering,
      ``GL3LLC.LocalWeil.unramified_induction,
      ``GL3LLC.LocalWeil.inertia_of_not_three,
      ``GL3LLC.LocalWeil.wild_of_not_three,
      ``GL3LLC.LocalWeil.weil_conductor_lowering,
      ``GL3LLC.LocalWeil.primitive_rank_one,
      ``GL3LLC.LocalWeil.exists_unramified_cubic]),
    (foundations, [
      ``GL3LLC.CubicSourceUnits.cube_div_norm_mem,
      ``GL3LLC.CubicSourceUnits.principal_pow,
      ``GL3LLC.CubicSourceUnits.quasiChar_pow,
      ``GL3LLC.CubicSourceUnits.addChar_pow,
      ``GL3LLC.CubicSourceGaussian.norm_order,
      ``GL3LLC.CubicSourceGaussian.factor_fourth,
      ``GL3LLC.CubicSourceGaussian.stationary_norm,
      ``GL3LLC.NormPullbackConstants.norm_trace_baseChange,
      ``GL3LLC.NormPullbackConstants.norm_trace_coprime,
      ``GL3LLC.NormPullbackConstants.norm_trace_power,
      ``GL3LLC.NormPullbackConstants.character_power,
      ``GL3LLC.NormPullbackConstants.conceptual,
      ``GL3LLC.NormPullbackConstants.ratio_fourth,
      ``GL3LLC.NormPullbackConstants.cancel_fourth,
      ``GL3LLC.TameQuadraticPullback.second_coefficient,
      ``GL3LLC.TameQuadraticPullback.third_bounds,
      ``GL3LLC.TameQuadraticPullback.log_norm,
      ``GL3LLC.TameQuadraticPullback.quadratic,
      ``GL3LLC.TameQuadraticPullback.linearizes,
      ``GL3LLC.CubicWeil.exists_linearizer,
      ``GL3LLC.CubicWeil.linearizes_mul_tame,
      ``GL3LLC.CubicParameter.exists_shift_of_linearizes,
      ``GL3LLC.CubicParameter.exists_linearized_shift,
      ``GL3LLC.CubicParameter.rescaled_model,
      ``GL3LLC.CubicParameter.rescaled_linearizes,
      ``GL3LLC.CubicParameter.rescaled_factor,
      ``GL3LLC.CyclicEpsilonScale.scaled_data,
      ``GL3LLC.CyclicEpsilonScale.line_scale,
      ``GL3LLC.CubicScalarTwist.stationaryGaussian_fourth,
      ``GL3LLC.LocalWeil.lineEpsilon_fourth,
      ``GL3LLC.LocalWeil.principal_of_map,
      ``GL3LLC.ThreePrimary.mul,
      ``GL3LLC.ThreePrimary.div,
      ``GL3LLC.ThreePrimary.of_cube,
      ``GL3LLC.ThreePrimary.descend]),
    (foundations ++ gjInputs, [
      ``GL3LLC.NormPullbackConstants.epsilon_half]),
    (foundations ++ typeInputs ++ gjInputs, [
      ``GL3LLC.CubicParameter.conceptual_factor_at,
      ``GL3LLC.CubicParameter.conceptual_factor,
      ``GL3LLC.CubicParameter.rescaled_epsilon,
      ``GL3LLC.CubicParameter.tame_twist_factor]),
    (weilInputs, [
      ``GL3LLC.CyclicEpsilonScale.lambda_scale,
      ``GL3LLC.CyclicEpsilonScale.induced_scale,
      ``GL3LLC.CyclicEpsilonScale.twist_scale]),
    (weilInputs ++ gjInputs ++ typeInputs, [
      ``GL3LLC.CubicParameter.scale_match,
      ``GL3LLC.CubicParameter.match_class]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor], [
      ``GL3LLC.CubicInductionConstant.langlandsConstant_fourth,
      ``GL3LLC.LocalWeil.restriction_fourth]),
    (weilInputs ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class], [
      ``GL3LLC.LocalWeil.descend_class]),
    (weilInputs ++ typeInputs ++ gjInputs ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence], [
      ``GL3LLC.CubicParameter.primary_ratio]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence], [
      ``GL3LLC.CubicParameter.descend_twist,
      ``GL3LLC.CubicParameter.norm_descent]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set], [
      ``GL3LLC.CubicParameter.tame_descent]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class] ++ [``GL3LLC.LocalWeil.ClassicalRefinement.congruence] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic], [
      ``GL3LLC.CubicParameter.mixed_matching,
      ``GL3LLC.CubicParameter.mixed_all_minimal]),
    (foundations, [
      ``GL3LLC.BoundaryGaloisFactors.normalized_as_trace,
      ``GL3LLC.CubicParameter.shifted_pullback,
      ``GL3LLC.BoundaryAutomorphicInvariant.norm_shift,
      ``GL3LLC.SelfTwist.invariant_line_of_permuted,
      ``GL3LLC.BoundaryNoStableLine.fixed_imp_one,
      ``GL3LLC.BoundaryNoStableLine.orbit_injective,
      ``GL3LLC.BoundaryNoStableLine.no_stable_line,
      ``GL3LLC.BoundaryNoStableLine.plane_no_stable_line]),
    (foundations ++ typeInputs ++ gjInputs, [
      ``GL3LLC.BoundaryAutomorphicInvariant.epsilon_data,
      ``GL3LLC.BoundaryAutomorphicInvariant.epsilon_pull,
      ``GL3LLC.CubicParameter.boundary_high_automorphic]),
    (weilInputs, [
      ``GL3LLC.BoundaryGaloisFactors.det_conjugate,
      ``GL3LLC.BoundaryProjectiveTwist.relabel_pull,
      ``GL3LLC.BoundaryProjectiveTwist.pairing_invariant]),
    (weilInputs ++ [``GL3LLC.LocalWeil.recMap_conjugation], [
      ``GL3LLC.BoundaryGaloisFactors.lift_pull,
      ``GL3LLC.BoundaryGaloisFactors.line_pull,
      ``GL3LLC.BoundaryProjectiveTwist.relabel_conjugation,
      ``GL3LLC.BoundaryProjectiveTwist.exists_twist,
      ``GL3LLC.BoundaryPrimitive.primitive]),
    (weilInputs ++ gjInputs ++ [``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.GodementJacquet.local_converse], [
      ``GL3LLC.BoundaryGaloisFactors.epsilon_pull,
      ``GL3LLC.BoundaryGaloisFactors.weil_pull,
      ``GL3LLC.BoundaryGaloisFactors.stable_selfTwists,
      ``GL3LLC.BoundaryGaloisFactors.conjugate_factors,
      ``GL3LLC.CubicParameter.high_of_matches]),
    (weilInputs ++ typeInputs ++ gjInputs ++ [``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.GodementJacquet.local_converse], [
      ``GL3LLC.BoundaryTameBase.automorphic_invariant,
      ``GL3LLC.BoundaryTameBase.linear_invariance]),
    (weilInputs ++ inertiaInputs ++ [``GL3LLC.LocalWeil.tame_quotient, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.DeligneHenniart.tame_tensor], [
      ``GL3LLC.LocalWeil.inertia_of_wild_restriction,
      ``GL3LLC.LocalWeil.tame_extension,
      ``GL3LLC.LocalWeil.swan_tame_restriction,
      ``GL3LLC.LocalWeil.tame_extension_swan]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.tame_tensor] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set], [
      ``GL3LLC.CubicParameter.boundary_extension]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.congruence_irreducible, ``GL3LLC.DeligneHenniart.variation_line,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor], [
      ``GL3LLC.CubicParameter.boundary_high_match]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.congruence_irreducible, ``GL3LLC.DeligneHenniart.variation_line,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set], [
      ``GL3LLC.CubicParameter.tame_high_descent]),
    (comparisonInputs ++ [``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.congruence_irreducible, ``GL3LLC.DeligneHenniart.variation_line,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor] ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ modelInputs ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic], [
      ``GL3LLC.CubicParameter.mixed_high_matching]),
    (foundations, [
      ``GL3LLC.TorusProduct.common_eigenvector,
      ``GL3LLC.AutomorphicCubic.adapted_of_phase,
      ``GL3LLC.AutomorphicCubic.scaled_order,
      ``GL3LLC.AutomorphicCubic.rescale_adapted,
      ``GL3LLC.BoundaryTraceResidue.exists_trace,
      ``GL3LLC.BoundaryTraceResidue.residue_card,
      ``GL3LLC.BoundaryTraceResidue.residue_trace,
      ``GL3LLC.BoundaryTraceResidue.absolute_residue_trace,
      ``GL3LLC.BoundaryTraceResidue.trace_character,
      ``GL3LLC.BoundaryTraceNormalization.divideByUnit_apply,
      ``GL3LLC.BoundaryTraceNormalization.index_prime,
      ``GL3LLC.BoundaryTraceNormalization.ord_index,
      ``GL3LLC.BoundaryTraceNormalization.ord_index_top,
      ``GL3LLC.BoundaryTraceNormalization.index_square,
      ``GL3LLC.BoundaryTraceNormalization.exists_normalized,
      ``GL3LLC.BoundaryPrimedQuartic.unit_order,
      ``GL3LLC.BoundaryPrimedQuartic.N_order,
      ``GL3LLC.BoundaryPrimedQuartic.s_order,
      ``GL3LLC.BoundaryPrimedQuartic.scale_order,
      ``GL3LLC.BoundaryPrimedQuartic.leading_B,
      ``GL3LLC.BoundaryPrimedQuartic.primed_ratio,
      ``GL3LLC.BoundaryPrimedQuartic.leading_s,
      ``GL3LLC.BoundaryPrimedQuartic.leading_B_sq,
      ``GL3LLC.BoundaryPrimedQuartic.primed_splits,
      ``GL3LLC.BoundaryPrimedQuartic.primed_correspondence,
      ``GL3LLC.BoundaryPrimedQuartic.primed_root_square,
      ``GL3LLC.BoundaryPrimedQuartic.exists_primed_root,
      ``GL3LLC.CubicParameter.galois_of_quadratic_discriminant,
      ``GL3LLC.CubicParameter.boundary_galois,
      ``GL3LLC.CubicParameter.pullback_order,
      ``GL3LLC.CubicParameter.pullback_prime,
      ``GL3LLC.CubicParameter.pullback_phase,
      ``GL3LLC.CubicParameter.pullback_swan,
      ``GL3LLC.CubicParameter.pullback_center,
      ``GL3LLC.CubicParameter.pullback_generator,
      ``GL3LLC.CubicParameter.pullback_depressed,
      ``GL3LLC.BoundaryCompositum.exists_lift,
      ``GL3LLC.BoundaryCompositum.exists_lift_of_cubic,
      ``GL3LLC.BoundaryCompositum.normUnits_invariant,
      ``GL3LLC.BoundaryCompositum.compNorm_invariant,
      ``GL3LLC.BoundaryCompositum.trace_pullback_invariant,
      ``GL3LLC.BoundaryCompositum.normalized_trace_invariant,
      ``GL3LLC.BoundaryTwistDigits.digit_eq,
      ``GL3LLC.BoundaryTwistDigits.exists_digit_equiv,
      ``GL3LLC.BoundaryPairingTransport.determinant_formula,
      ``GL3LLC.BoundaryPairingTransport.invariant,
      ``GL3LLC.BoundaryCharacterAction.unit_mem_iff,
      ``GL3LLC.BoundaryCharacterAction.pull_apply,
      ``GL3LLC.BoundaryCharacterAction.pull_symm,
      ``GL3LLC.BoundaryCharacterAction.pull_one,
      ``GL3LLC.BoundaryCharacterAction.pull_mul,
      ``GL3LLC.BoundaryCharacterAction.pull_conductor,
      ``GL3LLC.BoundaryCharacterAction.data_character,
      ``GL3LLC.BoundaryCharacterAction.data_conductor,
      ``GL3LLC.BoundaryCharacterAction.pull_linear,
      ``GL3LLC.BoundaryCharacterAction.twistCoefficient,
      ``GL3LLC.BoundaryCharacterAction.digit_equivariant,
      ``GL3LLC.BoundaryTameBase.upper_bound,
      ``GL3LLC.GodementJacquet.twist_twist,
      ``GL3LLC.GodementJacquet.twist_cube_center,
      ``GL3LLC.SelfTwist.exists_projective_twist,
      ``GL3LLC.MonomialInduction.twistCongr,
      ``GL3LLC.LocalWeil.smoothChar_selfTwist]),
    (foundations ++ typeInputs ++ gjInputs, [
      ``GL3LLC.AutomorphicCubic.scaled_models,
      ``GL3LLC.CubicParameter.boundary_norm_pullback]),
    (weilInputs, [
      ``GL3LLC.LocalWeil.mem_selfTwists,
      ``GL3LLC.LocalWeil.selfTwistsEquivOfPos,
      ``GL3LLC.LocalWeil.selfTwistsEquiv,
      ``GL3LLC.LocalWeil.selfTwistsEquiv_apply,
      ``GL3LLC.LocalWeil.card_selfTwists,
      ``GL3LLC.LocalWeil.selfTwist_cube,
      ``GL3LLC.LocalWeil.selfTwist_iso,
      ``GL3LLC.LocalWeil.epsilon_selfTwist,
      ``GL3LLC.LocalWeil.smooth_conjugate,
      ``GL3LLC.LocalWeil.vectorInduced_conjugate,
      ``GL3LLC.LocalWeil.induced_conjugate,
      ``GL3LLC.LocalWeil.lineEpsilon_conjugate,
      ``GL3LLC.LocalWeil.projective_lift,
      ``GL3LLC.LocalWeil.invariant_of_conjugation]),
    (weilInputs ++ [``GL3LLC.LocalWeil.vector_induction], [
      ``GL3LLC.LocalWeil.epsilon_conjugate]),
    (weilInputs ++ gjInputs, [
      ``GL3LLC.CubicComparison.epsilon_all]),
    (weilInputs ++ gjInputs ++ [``GL3LLC.GodementJacquet.local_converse], [
      ``GL3LLC.GodementJacquet.converse_twist,
      ``GL3LLC.CubicComparison.selfTwists_le,
      ``GL3LLC.CubicComparison.selfTwists_eq,
      ``GL3LLC.CubicComparison.projective_rigidity]),
    (comparisonInputs ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation], [
      ``GL3LLC.CubicParameter.cyclic_match]),
    (weilInputs ++ gjInputs ++ typeInputs ++ [``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set], [
      ``GL3LLC.CubicParameter.matched_twist_digits]),
    (comparisonInputs ++ dvrInputs ++ [perturb, ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.GodementJacquet.local_converse, ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set], [
      ``GL3LLC.BoundaryTameBase.cyclic_twists]),
    (foundations, [
      ``GL3LLC.BoundaryOcticDigits.square_order,
      ``GL3LLC.BoundaryOcticDigits.ratio_order,
      ``GL3LLC.BoundaryOcticDigits.squareDigit_ne_zero,
      ``GL3LLC.BoundaryOcticDigits.ratioDigit_ne_zero,
      ``GL3LLC.BoundaryOcticDigits.squareDigit_equation,
      ``GL3LLC.BoundaryOcticDigits.ratioDigit_sq_mul,
      ``GL3LLC.BoundaryOcticDigits.ratioDigit_mul,
      ``GL3LLC.BoundaryOcticDigits.ratioDigit_eq_one_iff,
      ``GL3LLC.BoundaryOcticDigits.ratioDigit_eq_iff,
      ``GL3LLC.BoundaryOcticInertia.parity,
      ``GL3LLC.BoundaryOcticGalois.crossed_four,
      ``GL3LLC.BoundaryOcticGalois.root_conjugate,
      ``GL3LLC.BoundaryOcticGalois.exists_root,
      ``GL3LLC.BoundaryOcticGalois.square_action,
      ``GL3LLC.BoundaryOcticGalois.ratio_transport,
      ``GL3LLC.BoundaryOcticGalois.ratio_mul,
      ``GL3LLC.BoundaryOcticGalois.ratio_sq,
      ``GL3LLC.BoundaryOcticGalois.ratio_neg,
      ``GL3LLC.BoundaryOcticGalois.ratio_kernel,
      ``GL3LLC.BoundaryOcticGalois.cyclic_four,
      ``GL3LLC.BoundaryOctic.residue_three,
      ``GL3LLC.BoundaryOctic.degree_bounds,
      ``GL3LLC.BoundaryOctic.boundary_tame_splitting,
      ``GL3LLC.BoundaryOcticLines.same_line_iff,
      ``GL3LLC.BoundaryOcticLines.quartic_separable,
      ``GL3LLC.BoundaryOcticLines.quartic_iff,
      ``GL3LLC.BoundaryOcticLines.mem_quartic_iff,
      ``GL3LLC.BoundaryOcticLines.quartic_image,
      ``GL3LLC.BoundaryOcticLines.quartic_splits,
      ``GL3LLC.BoundaryOcticLines.quartic_card,
      ``GL3LLC.BoundaryOcticPlane.root_card,
      ``GL3LLC.BoundaryOcticPlane.four_dvd,
      ``GL3LLC.BoundaryOcticPlane.scaledS_mem,
      ``GL3LLC.BoundaryOcticPlane.scaledB_order,
      ``GL3LLC.BoundaryOcticPlane.scaledB_ne_zero,
      ``GL3LLC.BoundaryOcticPlane.digit_equation,
      ``GL3LLC.BoundaryOcticPlane.digit_injective,
      ``GL3LLC.BoundaryOcticPlane.digitEquiv_apply,
      ``GL3LLC.BoundaryOcticPlane.splits,
      ``GL3LLC.BoundaryOcticPlane.finrank,
      ``GL3LLC.BoundaryOcticPlane.digit_galois,
      ``GL3LLC.BoundaryOcticPlane.faithful,
      ``GL3LLC.BoundaryOcticPlane.digit_mem,
      ``GL3LLC.BoundaryOcticPlane.zero_or_digit,
      ``GL3LLC.BoundaryOcticPlane.planeAction_apply,
      ``GL3LLC.BoundaryOcticPlane.planeAction_injective,
      ``GL3LLC.BoundaryOcticPlane.projective,
      ``GL3LLC.BoundaryOcticPlane.exists_projective,
      ``GL3LLC.BoundaryTameDescent.boundaryRootPairing_add_left,
      ``GL3LLC.BoundaryTameDescent.boundaryRootPairing_add_right,
      ``GL3LLC.BoundaryTameDescent.boundaryRootPairing_cube_eq_self,
      ``GL3LLC.BoundaryTameDescent.boundaryRootPairing_zero_iff_same_line,
      ``GL3LLC.BoundaryTameDescent.boundaryRootPairing_nondegenerate,
      ``GL3LLC.BoundaryOcticPairing.pairing_basis_ne_zero,
      ``GL3LLC.BoundaryOcticPairing.det_of_pairing,
      ``GL3LLC.BoundaryOcticPairing.scale_fourth,
      ``GL3LLC.BoundaryOcticPairing.pairing_invariant,
      ``GL3LLC.BoundaryOcticPairing.planeAction_det,
      ``GL3LLC.BoundaryCompositum.tensor_isField,
      ``GL3LLC.BoundaryCompositum.exists_local_structure,
      ``GL3LLC.BoundaryCompositum.valuative_of_tower,
      ``GL3LLC.BoundaryCompositum.exists_compositum,
      ``GL3LLC.BoundaryCompositum.exists_tensor_equiv,
      ``GL3LLC.BoundaryCompositum.norm_baseChange,
      ``GL3LLC.BoundaryCompositum.trace_baseChange,
      ``GL3LLC.BoundaryCompositum.norm_commute,
      ``GL3LLC.BoundaryCompositum.trace_commute,
      ``GL3LLC.BoundaryCompositum.norm_scalar_mul,
      ``GL3LLC.BoundaryCompositum.trace_rescaled,
      ``GL3LLC.BoundaryCompositum.norm_from_T,
      ``GL3LLC.BoundaryCompositum.norm_from_E,
      ``GL3LLC.BoundaryCompositum.trace_from_T,
      ``GL3LLC.BoundaryCompositum.trace_from_E,
      ``GL3LLC.BoundaryFieldPullback.norm_half_bounds,
      ``GL3LLC.BoundaryFieldPullback.norm_mem,
      ``GL3LLC.BoundaryFieldPullback.triviality,
      ``GL3LLC.BoundaryFieldPullback.linearization,
      ``GL3LLC.BoundaryFieldPullback.linearization_trace,
      ``GL3LLC.BoundaryFieldPullback.wild_conductor,
      ``GL3LLC.BoundaryFieldPullback.swan]),
    (foundations, [
      ``GL3LLC.CubicParameter.shift_character,
      ``GL3LLC.CubicParameter.shift_character_iff,
      ``GL3LLC.CubicParameter.unit_conj_layers,
      ``GL3LLC.CubicParameter.unit_conj_U,
      ``GL3LLC.CubicParameter.unit_layer,
      ``GL3LLC.CubicParameter.shift_normalizes,
      ``GL3LLC.CubicParameter.matrix_depth,
      ``GL3LLC.CubicParameter.translationBasis_apply,
      ``GL3LLC.CubicParameter.translate_pow,
      ``GL3LLC.CubicParameter.translate_add,
      ``GL3LLC.CubicParameter.translate_matrix,
      ``GL3LLC.CubicParameter.translation_inv,
      ``GL3LLC.CubicParameter.translation_add,
      ``GL3LLC.CubicParameter.translate_sub_mem,
      ``GL3LLC.CubicParameter.translation_depth,
      ``GL3LLC.CubicParameter.translation_error,
      ``GL3LLC.CubicParameter.translation_error_depth,
      ``GL3LLC.CubicParameter.translation_beta_matrix,
      ``GL3LLC.CubicParameter.translation_test_trace,
      ``GL3LLC.CubicParameter.test_depth,
      ``GL3LLC.CubicParameter.test_norm_phase,
      ``GL3LLC.CubicParameter.test_norm,
      ``GL3LLC.CubicParameter.self_twist_intertwines,
      ``GL3LLC.CubicParameter.translated_displacement,
      ``GL3LLC.CubicParameter.translated_phase_trivial,
      ``GL3LLC.CubicParameter.translated_phase,
      ``GL3LLC.CubicParameter.second_bound,
      ``GL3LLC.CompactInducedLine.IntertwinesPair.conjugate,
      ``GL3LLC.AutomorphicSelfTwist.inverse_equiv,
      ``GL3LLC.AutomorphicSelfTwist.mem_X,
      ``GL3LLC.AutomorphicSelfTwist.coe_X,
      ``GL3LLC.AutomorphicSelfTwist.conductor,
      ``GL3LLC.AutomorphicSelfTwist.eq_iff_digit_eq,
      ``GL3LLC.AutomorphicSelfTwist.eq_iff_leading_eq,
      ``GL3LLC.AutomorphicSelfTwist.card_le_nine,
      ``GL3LLC.AutomorphicSelfTwist.selfTwistingCharacters_bound,
      ``GL3LLC.BoundaryOcticOrder.octic_monic,
      ``GL3LLC.BoundaryOcticOrder.octic_natDegree,
      ``GL3LLC.BoundaryOcticOrder.mem_rootSet_iff,
      ``GL3LLC.BoundaryOcticOrder.constant_order,
      ``GL3LLC.BoundaryOcticOrder.root_order,
      ``GL3LLC.BoundaryOcticOrder.root_unique,
      ``GL3LLC.BoundaryOcticOrder.separable,
      ``GL3LLC.BoundaryOcticZero.exists_generator,
      ``GL3LLC.BoundaryOcticZero.degree_dvd_eight,
      ``GL3LLC.BoundaryOcticZero.degree_and_ramification,
      ``GL3LLC.BoundaryOcticZero.four_dvd_ramification_mul,
      ``GL3LLC.BoundaryOcticRatios.frobenius_pair,
      ``GL3LLC.BoundaryOcticRatios.pair_identity,
      ``GL3LLC.BoundaryOcticRatios.ratio_sign,
      ``GL3LLC.BoundaryOcticRatios.ratio_fixed,
      ``GL3LLC.BoundaryOcticRatios.ratio_swap,
      ``GL3LLC.BoundaryOcticRatios.frobenius_ratio_twice,
      ``GL3LLC.BoundaryOcticRatios.frobenius_ratio_mul,
      ``GL3LLC.BoundaryOcticRatios.root_action,
      ``GL3LLC.BoundaryOcticRatios.root_twice,
      ``GL3LLC.BoundaryOcticRatios.ratio_fixed_of_fixed,
      ``GL3LLC.BoundaryOcticRatios.ratio_mul_of_ne,
      ``GL3LLC.BoundaryOcticRatios.ratio_action,
      ``GL3LLC.BoundaryResidueAction.fixes_base,
      ``GL3LLC.BoundaryResidueAction.action_residue,
      ``GL3LLC.BoundaryResidueAction.action_reduce,
      ``GL3LLC.BoundaryResidueAction.action_teichmuller,
      ``GL3LLC.BoundaryResidueAction.ker_action,
      ``GL3LLC.BoundaryResidueAction.descent,
      ``GL3LLC.BoundaryResidueAction.action_surjective,
      ``GL3LLC.BoundaryResidueAction.exists_frobenius]),
    (foundations ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy], [
      ``GL3LLC.CubicParameter.self_twist_shift,
      ``GL3LLC.CubicParameter.self_twist_precision]),
    (foundations ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.same_set], [
      ``GL3LLC.CubicParameter.self_twist_normalizer]),
    (foundations ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set], [
      ``GL3LLC.CubicParameter.translation_unit,
      ``GL3LLC.CubicParameter.self_twist_unit_identity,
      ``GL3LLC.CubicParameter.self_twist_phase,
      ``GL3LLC.CubicParameter.self_twist_lower,
      ``GL3LLC.CubicParameter.self_twist_test,
      ``GL3LLC.CubicParameter.self_twist_exact]),
    (foundations ++ [``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set] ++ typeInputs ++ gjInputs, [
      ``GL3LLC.CubicParameter.self_twist_leading,
      ``GL3LLC.CubicParameter.source_self_twist_bound]),
    (foundations, [
      ``GL3LLC.LocalWeil.lower_card_le,
      ``GL3LLC.LocalWeil.cubic_permutation_bound,
      ``GL3LLC.LocalWeil.cubic_lower_residueDegree,
      ``GL3LLC.LocalWeil.cubic_break_derivative,
      ``GL3LLC.LocalWeil.cubic_break_different,
      ``GL3LLC.HighTwistDescentScalar.ratio_pow,
      ``GL3LLC.HighTwistDescentScalar.descend,
      ``GL3LLC.CompactInducedLine.IsInduced.of_equiv,
      ``GL3LLC.CubicParameter.self_twist_model,
      ``GL3LLC.CubicParameter.self_twist_cube,
      ``GL3LLC.CubicParameter.tame_cubic_unramified,
      ``GL3LLC.CubicParameter.depressed_norm_linear,
      ``GL3LLC.CubicParameter.depressed_norm_quadratic,
      ``GL3LLC.CubicParameter.shift_scalar_order,
      ``GL3LLC.CubicParameter.shift_relation,
      ``GL3LLC.CubicParameter.shift_bound,
      ``GL3LLC.CubicParameter.negative_shift_error,
      ``GL3LLC.AutomorphicLowNorm.norm_error,
      ``GL3LLC.AutomorphicLowNorm.norm_mem,
      ``GL3LLC.AutomorphicLowNorm.norm_digit,
      ``GL3LLC.AutomorphicLowNorm.exists_norm_congruent,
      ``GL3LLC.AutomorphicLowNorm.low_norm,
      ``GL3LLC.AutomorphicLeadingRoot.frobenius_duality,
      ``GL3LLC.AutomorphicLeadingRoot.residue_root,
      ``GL3LLC.AutomorphicLeadingRoot.leading_root,
      ``GL3LLC.AutomorphicRootBound.digit_eq_iff,
      ``GL3LLC.AutomorphicRootBound.eq_iff_digit_eq,
      ``GL3LLC.AutomorphicRootBound.card_le_nine]),
    (foundations ++ typeInputs ++ gjInputs, [
      ``GL3LLC.CubicParameter.self_twist_upper,
      ``GL3LLC.CubicParameter.self_twist_norm,
      ``GL3LLC.CubicParameter.self_twist_range]),
    (weilInputs, [
      ``GL3LLC.LocalWeil.small_inclusion,
      ``GL3LLC.LocalWeil.smooth_restrict,
      ``GL3LLC.LocalWeil.determinant_restrict,
      ``GL3LLC.LocalWeil.determinant_restrict_iso,
      ``GL3LLC.LocalWeil.determinant_restrict_norm,
      ``GL3LLC.LocalWeil.determinant_restrict_base,
      ``GL3LLC.LocalWeil.restrict_twist,
      ``GL3LLC.LocalWeil.restrict_twist_iso,
      ``GL3LLC.LocalWeil.determinant_restrict_twist_iso,
      ``GL3LLC.LocalWeil.finrank_permutationTensor,
      ``GL3LLC.LocalWeil.smooth_permutationTensor,
      ``GL3LLC.LocalWeil.finrank_vectorInduced,
      ``GL3LLC.LocalWeil.smooth_vectorInduced,
      ``GL3LLC.LocalWeil.projection_formula,
      ``GL3LLC.LocalWeil.determinant_lift,
      ``GL3LLC.LocalWeil.permutation_determinant_sq,
      ``GL3LLC.LocalWeil.no_wild_fixed]),
    (weilInputs ++ inertiaInputs ++ [``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction, ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.DeligneHenniart.congruence_irreducible, ``GL3LLC.DeligneHenniart.variation_line,
      ``GL3LLC.DeligneHenniart.permutation_line, ``GL3LLC.DeligneHenniart.tame_tensor], [
      ``GL3LLC.LocalWeil.epsilon_vector_induced,
      ``GL3LLC.LocalWeil.wild_fixes_points,
      ``GL3LLC.LocalWeil.restriction_square,
      ``GL3LLC.LocalWeil.restriction_line_square,
      ``GL3LLC.LocalWeil.permutation_high,
      ``GL3LLC.LocalWeil.high_ratio_primary,
      ``GL3LLC.LocalWeil.high_twist_descent,
      ``GL3LLC.LocalWeil.high_weil_at,
      ``GL3LLC.LocalWeil.high_weil,
      ``GL3LLC.LocalWeil.cyclic_equality_high,
      ``GL3LLC.CyclicHighNorm.cyclic_induced_high]),
    (foundations, [
      ``GL3LLC.CyclicCubicDerivative.cube,
      ``GL3LLC.CyclicCubicDerivative.moves_uniformizer,
      ``GL3LLC.CyclicCubicDerivative.factorization,
      ``GL3LLC.CyclicCubicDerivative.derivative,
      ``GL3LLC.CyclicCubicDerivative.exists_break,
      ``GL3LLC.CyclicCubicVariation.unit_digit,
      ``GL3LLC.CyclicCubicVariation.digit_unique,
      ``GL3LLC.CyclicCubicVariation.difference,
      ``GL3LLC.CyclicCubicVariation.unit_difference,
      ``GL3LLC.CyclicCubicVariation.unit_quotient,
      ``GL3LLC.CyclicCubicVariation.principal_quotient,
      ``GL3LLC.CyclicCubicVariation.double_quotient,
      ``GL3LLC.CyclicCubicVariation.exists_digit,
      ``GL3LLC.CyclicCubicVariation.conjugate_digit,
      ``GL3LLC.CyclicCubicVariation.quotient_digit,
      ``GL3LLC.CyclicCubicVariation.double_digit,
      ``GL3LLC.CyclicCubicQuotient.units_continuous,
      ``GL3LLC.CyclicCubicQuotient.quotient,
      ``GL3LLC.CyclicCubicQuotient.quotient_apply,
      ``GL3LLC.CyclicCubicQuotient.quotient_eq,
      ``GL3LLC.CyclicCubicQuotient.second_unramified,
      ``GL3LLC.CyclicCubicQuotient.second_eq_one_iff,
      ``GL3LLC.CyclicCubicQuotient.second_uniformizer,
      ``GL3LLC.CyclicCubicQuotient.exists_second_uniformizer,
      ``GL3LLC.CyclicCubicQuotient.second_invariant,
      ``GL3LLC.CyclicCubicQuotient.second_cube,
      ``GL3LLC.CyclicCubicQuotient.quotient_cube,
      ``GL3LLC.CyclicCubicQuotient.quotient_conductor,
      ``GL3LLC.CyclicCubicQuotient.quotient_ne_one,
      ``GL3LLC.CubicParameter.cyclic_derivative_digit,
      ``GL3LLC.CubicParameter.boundary_inducing_digit,
      ``GL3LLC.CubicParameter.cyclic_break,
      ``GL3LLC.MonomialInduction.Frame.cyclic_selfTwists,
      ``GL3LLC.MonomialInduction.Frame.cyclic_selfTwist_card,
      ``GL3LLC.CubicEmbeddingRepresentation.permutationSign_eq_one_of_odd,
      ``GL3LLC.LocalWeil.permutationSign_points_of_odd,
      ``GL3LLC.CyclicHighNorm.trace_norm_bounds,
      ``GL3LLC.CyclicHighNorm.norm_error,
      ``GL3LLC.CyclicHighNorm.linearization,
      ``GL3LLC.CyclicHighNorm.high_norm,
      ``GL3LLC.DeligneHenniart.exists_coefficient,
      ``GL3LLC.DeligneHenniart.truncated,
      ``GL3LLC.DeligneHenniart.coefficient_value,
      ``GL3LLC.TameHighNorm.coefficient_eq_esymm,
      ``GL3LLC.TameHighNorm.coefficient_bound,
      ``GL3LLC.TameHighNorm.norm_bounds,
      ``GL3LLC.TameHighNorm.linearization,
      ``GL3LLC.TameHighNorm.high_norm,
      ``GL3LLC.TameHighCoefficient.trace_image_zero,
      ``GL3LLC.TameHighCoefficient.trace_conductor,
      ``GL3LLC.TameHighCoefficient.exists_pullback,
      ``GL3LLC.TameHighCoefficient.trace_trans,
      ``GL3LLC.TameHighCoefficient.compNorm_trans]),
    (foundations ++ [``GL3LLC.DeligneHenniart.variation_line], [
      ``GL3LLC.DeligneHenniart.high_line]),
    (weilInputs, [
      ``GL3LLC.CyclicHighNorm.twist_epsilon,
      ``GL3LLC.LocalWeil.inclusion_conjugation,
      ``GL3LLC.LocalWeil.determinant_induced_of_odd,
      ``GL3LLC.CubicInductionConstant.discriminantDet_eq_one_of_odd,
      ``GL3LLC.CubicWeil.sigma_eq_induced_of_odd,
      ``GL3LLC.CubicParameter.cyclic_second_phase]),
    (weilInputs ++ [``GL3LLC.DeligneHenniart.variation_line], [
      ``GL3LLC.CyclicHighNorm.induced_ratio]),
    (weilInputs ++ [``GL3LLC.LocalWeil.recMap_conjugation], [
      ``GL3LLC.LocalWeil.conjugation_lift,
      ``GL3LLC.LocalWeil.nine_of_invariant,
      ``GL3LLC.LocalWeil.cyclic_nine,
      ``GL3LLC.CubicParameter.boundary_cyclic_splitting]),
    (weilInputs ++ inertiaInputs ++ dvrInputs ++ [``GL3LLC.LocalWeil.tame_quotient, perturb, ``GL3LLC.LocalWeil.recMap_conjugation], [
      ``GL3LLC.CubicParameter.boundary_quartic_frobenius]),
    (foundations, [
      ``GL3LLC.CubicParameter.high_norm_ratio,
      ``GL3LLC.CubicParameter.high_character_value,
      ``GL3LLC.BoundaryQuarticFrobenius.four_roots,
      ``GL3LLC.BoundaryQuarticFrobenius.frobenius_pair,
      ``GL3LLC.BoundaryQuarticFrobenius.factorization,
      ``GL3LLC.BoundaryArtinSchreier.rootEquiv,
      ``GL3LLC.BoundaryArtinSchreier.rootEquiv_apply,
      ``GL3LLC.BoundaryArtinSchreier.rootEquiv_symm_apply,
      ``GL3LLC.BoundaryArtinSchreier.exists_solution_iff_trace,
      ``GL3LLC.BoundaryArtinSchreier.standard_phase_iff_trace,
      ``GL3LLC.BoundaryArtinSchreier.solution_card_iff_trace,
      ``GL3LLC.BoundaryArtinSchreier.splits_iff_trace,
      ``GL3LLC.BoundaryArtinSchreier.splits_iff_phase,
      ``GL3LLC.BoundaryArtinSchreier.splits_iff_other_root,
      ``GL3LLC.BoundaryArtinSchreier.splits_iff_phase_mul]),
    (foundations ++ dvrInputs, [
      ``GL3LLC.CubicParameter.correction_cube,
      ``GL3LLC.CubicParameter.correction_norm_uniformizer,
      ``GL3LLC.CubicParameter.boundary_norm_correction_value]),
    (foundations ++ typeInputs ++ gjInputs, [
      ``GL3LLC.CubicParameter.high_automorphic_at,
      ``GL3LLC.CubicParameter.high_automorphic]),
    (foundations, [
      ``GL3LLC.CubicParameter.boundary_coefficient,
      ``GL3LLC.CubicParameter.boundary_leading_gauss,
      ``GL3LLC.CubicParameter.boundary_derivative_stability,
      ``GL3LLC.CubicParameter.boundary_full_character]),
    (foundations ++ dvrInputs, [
      ``GL3LLC.CubicParameter.boundary_stationary_phase,
      ``GL3LLC.CubicParameter.normalized_lift]),
    (foundations ++ dvrInputs ++ [perturb], [
      ``GL3LLC.CubicParameter.boundary_one_layer,
      ``GL3LLC.CubicParameter.boundary_descent]),
    (weilInputs, [
      ``GL3LLC.CubicParameter.boundary_stationary_sum]),
    (weilInputs ++ dvrInputs, [
      ``GL3LLC.CubicParameter.boundary_stationary_cancel]),
    (weilInputs ++ inertiaInputs ++ dvrInputs ++ [``GL3LLC.LocalWeil.tame_quotient], [
      ``GL3LLC.CubicParameter.boundary_weil_formulas]),
    (weilInputs ++ inertiaInputs ++ dvrInputs ++ [``GL3LLC.LocalWeil.tame_quotient, perturb], [
      ``GL3LLC.CubicParameter.boundary_normalized_character]),
    (comparisonInputs ++ dvrInputs ++ [perturb], [
      ``GL3LLC.CubicParameter.mixed_boundary]),
    (comparisonInputs ++ modelInputs ++ dvrInputs ++ [perturb, ``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic], [
      ``GL3LLC.CubicParameter.mixed_reduction]),
    (foundations, [
      ``GL3LLC.CubicParameter.normalization_at,
      ``GL3LLC.CubicParameter.quadratic_discrepancy,
      ``GL3LLC.CubicParameter.layer_matrix,
      ``GL3LLC.CubicParameter.boundary_matching_uniformizer,
      ``GL3LLC.CubicParameter.boundary_cross_trace,
      ``GL3LLC.CubicParameter.lift_principalProduct,
      ``GL3LLC.CubicParameter.boundary_error_digit,
      ``GL3LLC.CubicParameter.boundary_top_representative,
      ``GL3LLC.CubicParameter.boundary_original_conductor,
      ``GL3LLC.CubicParameter.initial_cube,
      ``GL3LLC.CubicParameter.boundary_corrected_iff,
      ``GL3LLC.CubicParameter.model_scalar_action,
      ``GL3LLC.CubicParameter.boundary_different_stability,
      ``GL3LLC.CubicParameter.boundary_norm_scalar,
      ``GL3LLC.CubicParameter.boundary_ratio_residue,
      ``GL3LLC.CubicParameter.boundary_general_cube_phase,
      ``GL3LLC.CubicParameter.boundary_general_ratio,
      ``GL3LLC.CubicParameter.boundary_low_twist,
      ``GL3LLC.CubicParameter.boundary_high_twist,
      ``GL3LLC.CubicWeil.boundary_conductor]),
    (foundations ++ [perturb], [
      ``GL3LLC.CubicParameter.boundary_parameter]),
    (foundations ++ dvrInputs, [
      ``GL3LLC.CubicParameter.transport_corrected,
      ``GL3LLC.CubicParameter.boundary_top_action,
      ``GL3LLC.CubicParameter.boundary_linear,
      ``GL3LLC.CubicParameter.boundary_lift,
      ``GL3LLC.CubicParameter.initial_lift]),
    (weilInputs ++ inertiaInputs ++ [``GL3LLC.LocalWeil.tame_quotient], [
      ``GL3LLC.CubicWeil.boundary_twistConductors,
      ``GL3LLC.CubicWeil.boundary_weil,
      ``GL3LLC.CubicParameter.boundary_values_weil]),
    (weilInputs ++ inertiaInputs ++ [``GL3LLC.LocalWeil.tame_quotient] ++ dvrInputs ++ [perturb], [
      ``GL3LLC.CubicParameter.boundary_initial_character]),
    (foundations, [
      ``GL3LLC.CubicParameter.companion_change,
      ``GL3LLC.CubicParameter.depressed_trace,
      ``GL3LLC.CubicParameter.depressed_norm,
      ``GL3LLC.CubicParameter.trace_bound,
      ``GL3LLC.CubicParameter.choose_second,
      ``GL3LLC.CubicParameter.depressed_different,
      ``GL3LLC.CubicParameter.adapted_linear,
      ``GL3LLC.CubicParameter.depressed_swan,
      ``GL3LLC.CubicParameter.boundary_derivative_residue,
      ``GL3LLC.CubicParameter.boundary_quartic_action,
      ``GL3LLC.CubicParameter.boundary_ratio_derivative,
      ``GL3LLC.CubicParameter.boundary_cube_character,
      ``GL3LLC.CubicParameter.boundary_cube_principal,
      ``GL3LLC.MinimalCubicDerivative.ord_derivative,
      ``GL3LLC.BoundaryQuarticResidues.phase,
      ``GL3LLC.BoundaryCharacterExtension.exists_unique]),
    (foundations ++ [perturb], [
      ``GL3LLC.CubicParameter.adapted_perturb,
      ``GL3LLC.CubicParameter.trace_zero_parameter]),
    (foundations ++ classificationInputs ++ typeInputs ++ [perturb], [
      ``GL3LLC.CubicParameter.mixed_depressed]),
    (foundations ++ dvrInputs, [
      ``GL3LLC.CubicParameter.exists_corrector_weak,
      ``GL3LLC.CubicParameter.correction_normalizations,
      ``GL3LLC.CubicParameter.correction_top_value,
      ``GL3LLC.CubicParameter.correction_conductor,
      ``GL3LLC.CubicParameter.correction_base_unit,
      ``GL3LLC.CubicParameter.correction_base_principal]),
    (foundations, [
      ``GL3LLC.CubicResidueData.strict_compatibility,
      ``GL3LLC.CubicParameter.rebase_spec,
      ``GL3LLC.CubicParameter.initial_normalization,
      ``GL3LLC.CubicParameter.normalize_change,
      ``GL3LLC.StrictBetaNormalization.normalize_at_depth,
      ``GL3LLC.StrictLayerTransfer.transfer_sum,
      ``GL3LLC.StrictMatrixUniformizer.uniformizer_powers,
      ``GL3LLC.StrictPrincipalTransport.transport,
      ``GL3LLC.StrictLaurentStability.coefficient_close,
      ``GL3LLC.StrictJetStability.principal_eq,
      ``GL3LLC.CubicParameter.theta_transport,
      ``GL3LLC.CubicParameter.strict_phase_transport,
      ``GL3LLC.CubicParameter.discrepancy_matrix]),
    (foundations ++ dvrInputs, [
      ``GL3LLC.StrictCubicKappa.continuousKappa_principal,
      ``GL3LLC.StrictBaseJet.eq,
      ``GL3LLC.StrictCubicKappa.extensionJet_eq_of_trace_sub_mem,
      ``GL3LLC.CubicParameter.corrector_agreement,
      ``GL3LLC.CubicParameter.exists_corrector,
      ``GL3LLC.CubicParameter.corrected_start]),
    (foundations ++ [perturb], [
      ``GL3LLC.CubicParameter.perturb_normalized]),
    (foundations ++ dvrInputs ++ [perturb], [
      ``GL3LLC.CubicParameter.correct_one_layer,
      ``GL3LLC.CubicParameter.corrected_normal_form]),
    (comparisonInputs ++ classificationInputs ++ dvrInputs ++ [perturb], [
      ``GL3LLC.CubicParameter.strict_normal_form]),
    (comparisonInputs ++ classificationInputs ++ dvrInputs ++ [perturb,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic], [
      ``GL3LLC.CubicParameter.mixed_strict]),
    (foundations, [
      ``GL3LLC.TorusProduct.exists_occurring,
      ``GL3LLC.CubicEmbeddingConjugacy.exists_conjugator,
      ``GL3LLC.FieldLayerDual.exists_matrix,
      ``GL3LLC.CubicComparison.simpleAdapted_of_corrected,
      ``GL3LLC.CubicParameter.strict_discrepancy]),
    (foundations ++ [``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.CubicParameter.ramification]),
    (foundations ++ dvrInputs, [
      ``GL3LLC.StrictCubicKappa.Canonical.unique,
      ``GL3LLC.StrictCubicKappa.Canonical.trivial]),
    (foundations ++ [``GL3LLC.ClassicalIntertwining.admissible], [
      ``GL3LLC.CubicParameter.occurs_simple_of_deep]),
    (foundations ++ stratumInputs, [``GL3LLC.CubicParameter.exists_simple]),
    (foundations ++ classificationInputs, [
      ``GL3LLC.AutomorphicCubic.adapted_dimension]),
    (comparisonInputs ++ classificationInputs, [``GL3LLC.CubicComparison.strict_simple]),
    (modelInputs, [``GL3LLC.CubicParameter.minimal_cubic_types]),
    (modelInputs ++ gjInputs, [``GL3LLC.CubicParameter.swan_iff]),
    (foundations, [
      ``GL3LLC.CubicParameter.minimal,
      ``GL3LLC.CubicParameter.occurs_of_same,
      ``GL3LLC.CubicComparison.simpleAdapted_of_quadratic]),
    (foundations ++ classificationInputs ++ typeInputs ++
      [``GL3LLC.CubicParameter.ClassicalAdjustment.adapted], [
      ``GL3LLC.CubicParameter.adapted_model]),
    (foundations ++ gjInputs ++ classificationInputs ++ typeInputs ++
      [``GL3LLC.CubicParameter.ClassicalAdjustment.adapted], [
      ``GL3LLC.CubicParameter.swan]),
    (comparisonInputs ++ classificationInputs, [``GL3LLC.CubicComparison.deep_simple]),
    (comparisonInputs ++ classificationInputs ++
      [``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic], [
      ``GL3LLC.CubicParameter.deep_normal_form]),
    (foundations, [
      ``GL3LLC.CubicWildDifferent.w_pos,
      ``GL3LLC.CubicWildDifferent.exists_w,
      ``GL3LLC.CubicMinimalGenerator.adjoin_eq_top,
      ``GL3LLC.CubicMinimalGenerator.residue_adjoin_eq_top,
      ``GL3LLC.PlaneEigenvector.exists_fixed,
      ``GL3LLC.PlaneEigenvector.dimension,
      ``GL3LLC.PlaneEigenvector.heisenberg,
      ``GL3LLC.InvariantCubicPlane.existsUnique_invariant_line,
      ``GL3LLC.InvariantCubicPlane.lagrangian,
      ``GL3LLC.IwahoriQuadraticCharacter.phase_mul,
      ``GL3LLC.IwahoriQuadraticCharacter.nondegenerate,
      ``GL3LLC.AdaptedCompact.compact_mod_center,
      ``GL3LLC.AutomorphicCubic.principalProduct_relIndex,
      ``GL3LLC.AutomorphicCubic.adapted_exists_fixed,
      ``GL3LLC.AutomorphicCubic.even_type_line,
      ``GL3LLC.AutomorphicCubic.odd_type_dimension,
      ``GL3LLC.AutomorphicCubic.even_type_dimension,
      ``GL3LLC.AutomorphicCubic.even_adapted_model,
      ``GL3LLC.AutomorphicCubic.odd_adapted_model,
      ``GL3LLC.AutomorphicCubic.exists_unique_adapted_even,
      ``GL3LLC.AutomorphicCubic.exists_unique_adapted_odd,
      ``GL3LLC.AutomorphicCubic.simple_adapted_restriction,
      ``GL3LLC.AutomorphicCubic.exists_adapted_of_agrees,
      ``GL3LLC.AutomorphicCubic.induced_occurs_simple]),
    (foundations ++ [``GL3LLC.ClassicalIntertwining.minimal_intertwining], [
      ``GL3LLC.AutomorphicCubic.simple_intertwining,
      ``GL3LLC.AutomorphicCubic.inducing_intertwining]),
    (foundations ++ typeInputs, [
      ``GL3LLC.AutomorphicCubic.adapted_supercuspidal,
      ``GL3LLC.AutomorphicCubic.exists_induction_of_agrees]),
    (foundations ++ classificationInputs, [``GL3LLC.AutomorphicCubic.extract_adapted]),
    (foundations ++ classificationInputs ++ typeInputs, [
      ``GL3LLC.AutomorphicCubic.adapted_exhaustion,
      ``GL3LLC.AutomorphicCubic.unique_field_character]),
    (foundations ++ gjInputs ++ typeInputs, [``GL3LLC.AutomorphicCubic.all_automorphic_twists]),
    (foundations, [
      ``GL3LLC.DeterminantDescent.exists_unique,
      ``GL3LLC.DeterminantDescent.descent,
      ``GL3LLC.VectorInduction.transitivity,
      ``GL3LLC.AutomorphicCubic.central_character,
      ``GL3LLC.AutomorphicCubic.embUnit_conj_planeGroup,
      ``GL3LLC.AutomorphicCubic.planeTransversal_eq,
      ``GL3LLC.AutomorphicCubic.exists_planeTransversal,
      ``GL3LLC.AutomorphicCubic.normalized_core_sum,
      ``GL3LLC.AutomorphicCubic.high_sum,
      ``GL3LLC.CubicComparison.formulas_unique]),
    (foundations ++ [``GL3LLC.LocalWeil.inclusion_exists, ``GL3LLC.LocalWeil.projection_surjective],
      [``GL3LLC.LocalWeil.determinant_descent]),
    (foundations ++ gjInputs, [
      ``GL3LLC.GodementJacquet.finite_formula,
      ``GL3LLC.AutomorphicCubic.odd_value,
      ``GL3LLC.AutomorphicCubic.even_value,
      ``GL3LLC.AutomorphicCubic.automorphic_factors,
      ``GL3LLC.AutomorphicCubic.model_swan]),
    (foundations ++ gjInputs ++ inertiaInputs ++ [``GL3LLC.LocalWeil.tame_quotient, ``GL3LLC.LocalWeil.recMap],
      [``GL3LLC.CubicComparison.of_weil_formulas]),
    (comparisonInputs, [``GL3LLC.CubicComparison.deep]),
    (comparisonInputs ++ dvrInputs, [``GL3LLC.CubicComparison.strict_normalized]),
    (foundations, [
      ``GL3LLC.SelfTwist.pow_finrank,
      ``GL3LLC.SelfTwist.card_le,
      ``GL3LLC.SelfTwist.exists_nondegenerate_pairing,
      ``GL3LLC.CyclicRestriction.exists_self_twist,
      ``GL3LLC.CyclicRestriction.irreducible_of_coprime_quotients,
      ``GL3LLC.LocalWeil.finite_inertia_image,
      ``GL3LLC.LocalWeil.inertiaFixed_eq_bot,
      ``GL3LLC.LocalWeil.finite_image_of_finite_determinant,
      ``GL3LLC.DeterminantDescent.coboundary,
      ``GL3LLC.MonomialInduction.Frame.irreducible_of_no_extension,
      ``GL3LLC.MonomialInduction.Frame.twist_rep_iso,
      ``GL3LLC.EpsilonPower.exponent_recovery]),
    (foundations ++ [``GL3LLC.LocalWeil.inclusion_exists, ``GL3LLC.LocalWeil.projection_surjective],
      [``GL3LLC.LocalWeil.inclusion_range_index]),
    (foundations ++ [``GL3LLC.LocalWeil.frobenius_degree],
      [``GL3LLC.LocalWeil.exists_finite_unramified_twist]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer], [
      ``GL3LLC.CubicWeil.determinant_sigma]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.LocalWeil.epsilon_induced,
      ``GL3LLC.LocalWeil.artin_induced_of_residueDegree_one]),
    (inertiaInputs, [
      ``GL3LLC.LocalWeil.no_unramified_self_twist,
      ``GL3LLC.LocalWeil.irreducible_inertia]),
    (foundations ++ [``GL3LLC.LocalWeil.tame_quotient], [
      ``GL3LLC.LocalWeil.irreducible_wild_of_inertia]),
    (inertiaInputs ++ [``GL3LLC.LocalWeil.tame_quotient], [
      ``GL3LLC.LocalWeil.irreducible_wild]),
    (inertiaInputs ++ [``GL3LLC.LocalWeil.tame_quotient, ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.CubicWeil.WeilFormulas.wild]),
    (weilInputs, [``GL3LLC.CubicWeil.deep_weil_formulas]),
    (weilInputs ++ dvrInputs, [``GL3LLC.CubicWeil.strict_weil_formulas]),
    (foundations ++ dvrInputs, [
      ``GL3LLC.StrictCubicKappa.exists_uniform_correction]),
    (inductionInputs ++ normInputs ++ dvrInputs, [
      ``GL3LLC.StrictCubicKappa.exists_strict_twisted_local_constant,
      ``GL3LLC.StrictCubicKappa.exists_strict_central_formulas]),
    (foundations, [
      ``GL3LLC.CubicNormalOverfield.galoisOverF,
      ``GL3LLC.CubicNormalOverfield.localField,
      ``GL3LLC.CubicNormalOverfield.extendsF,
      ``GL3LLC.CubicTraceImage.trace_lattice_eq,
      ``GL3LLC.CubicTraceImage.traceAddCharData_conductor,
      ``GL3LLC.CubicTwistLinearizer.exists_coefficient,
      ``GL3LLC.CubicInductionConstant.determinantCharacter_permRep,
      ``GL3LLC.CubicInductionConstant.embedding_stabilizer,
      ``GL3LLC.CubicResidueData.basePsi_ne_one,
      ``GL3LLC.CubicTwistResidue.leading_residue_core,
      ``GL3LLC.CubicTwistResidue.leading_residue_scalar,
      ``GL3LLC.CubicScalarTwist.scalar_identity,
      ``GL3LLC.CubicDeepStationary.inducing_conductor]),
    (stabilizer, [
      ``GL3LLC.CubicInductionConstant.determinantCharacter_ind_one]),
    (stabilizer ++ normInputs ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity], [
      ``GL3LLC.CubicInductionConstant.discriminantDet_eq_basis]),
    (inductionInputs, [
      ``GL3LLC.CubicInductionConstant.langlandsConstant_eq_deltaFinite_det]),
    (inductionInputs ++ normInputs, [
      ``GL3LLC.CubicInductionConstant.langlandsConstant_eq_deltaFinite,
      ``GL3LLC.CubicInductionConstant.exists_langlandsConstant_gaussian,
      ``GL3LLC.CubicDeepStationary.exists_deep_twisted_local_constant,
      ``GL3LLC.CubicInductionConstant.lambdaOver_independent,
      ``GL3LLC.CubicDeepStationary.exists_deep_central_formulas])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

assert_no_sorry GL3LLC.CubicInductionConstant.langlandsConstant_eq_deltaFinite_det
assert_no_sorry GL3LLC.CubicInductionConstant.langlandsConstant_eq_deltaFinite
assert_no_sorry GL3LLC.CubicInductionConstant.exists_langlandsConstant_gaussian
assert_no_sorry GL3LLC.CubicDeepStationary.exists_deep_twisted_local_constant
assert_no_sorry GL3LLC.CubicInductionConstant.lambdaOver_independent

#print axioms GL3LLC.CubicTwistResidue.leading_residue_core
#print axioms GL3LLC.CubicTwistResidue.leading_residue_scalar
#print axioms GL3LLC.CubicScalarTwist.scalar_identity
#print axioms GL3LLC.CubicDeepStationary.inducing_conductor
#print axioms GL3LLC.CubicDeepStationary.exists_deep_central_formulas
assert_no_sorry GL3LLC.CubicDeepStationary.exists_deep_central_formulas

#print axioms GL3LLC.StrictCubicKappa.exists_uniform_correction
#print axioms GL3LLC.StrictCubicKappa.exists_strict_twisted_local_constant
assert_no_sorry GL3LLC.StrictCubicKappa.exists_uniform_correction
assert_no_sorry GL3LLC.StrictCubicKappa.exists_strict_twisted_local_constant
#print axioms GL3LLC.StrictCubicKappa.exists_strict_central_formulas
assert_no_sorry GL3LLC.StrictCubicKappa.exists_strict_central_formulas

#print axioms GL3LLC.SelfTwist.pow_finrank
#print axioms GL3LLC.SelfTwist.card_le
#print axioms GL3LLC.SelfTwist.exists_nondegenerate_pairing
#print axioms GL3LLC.CyclicRestriction.exists_self_twist
#print axioms GL3LLC.LocalWeil.finite_image_of_finite_determinant
#print axioms GL3LLC.DeterminantDescent.coboundary
#print axioms GL3LLC.CubicWeil.determinant_sigma
#print axioms GL3LLC.LocalWeil.epsilon_induced
#print axioms GL3LLC.LocalWeil.artin_induced_of_residueDegree_one
#print axioms GL3LLC.LocalWeil.irreducible_inertia
#print axioms GL3LLC.LocalWeil.irreducible_wild_of_inertia
#print axioms GL3LLC.LocalWeil.inclusion_range_index
#print axioms GL3LLC.LocalWeil.exists_finite_unramified_twist
#print axioms GL3LLC.CubicWeil.WeilFormulas.wild
#print axioms GL3LLC.CubicWeil.deep_weil_formulas
#print axioms GL3LLC.CubicWeil.strict_weil_formulas
assert_no_sorry GL3LLC.CubicWeil.WeilFormulas.wild
assert_no_sorry GL3LLC.CubicWeil.deep_weil_formulas
assert_no_sorry GL3LLC.CubicWeil.strict_weil_formulas

#print axioms GL3LLC.DeterminantDescent.exists_unique
#print axioms GL3LLC.DeterminantDescent.descent
#print axioms GL3LLC.LocalWeil.determinant_descent
#print axioms GL3LLC.VectorInduction.transitivity
#print axioms GL3LLC.AutomorphicCubic.central_character
#print axioms GL3LLC.AutomorphicCubic.normalized_core_sum
#print axioms GL3LLC.AutomorphicCubic.high_sum
#print axioms GL3LLC.GodementJacquet.finite_formula
#print axioms GL3LLC.AutomorphicCubic.automorphic_factors
#print axioms GL3LLC.AutomorphicCubic.all_automorphic_twists
#print axioms GL3LLC.CubicComparison.deep
#print axioms GL3LLC.CubicComparison.strict_normalized
assert_no_sorry GL3LLC.AutomorphicCubic.automorphic_factors
assert_no_sorry GL3LLC.AutomorphicCubic.all_automorphic_twists
assert_no_sorry GL3LLC.CubicComparison.deep
assert_no_sorry GL3LLC.CubicComparison.strict_normalized

#print axioms GL3LLC.InvariantCubicPlane.existsUnique_invariant_line
#print axioms GL3LLC.InvariantCubicPlane.lagrangian
#print axioms GL3LLC.IwahoriQuadraticCharacter.nondegenerate
#print axioms GL3LLC.AutomorphicCubic.principalProduct_relIndex
#print axioms GL3LLC.AutomorphicCubic.even_type_line
#print axioms GL3LLC.AutomorphicCubic.even_type_dimension
#print axioms GL3LLC.AutomorphicCubic.even_adapted_model
#print axioms GL3LLC.AutomorphicCubic.odd_adapted_model
#print axioms GL3LLC.AutomorphicCubic.adapted_exists_fixed
#print axioms GL3LLC.AutomorphicCubic.adapted_supercuspidal
#print axioms GL3LLC.AutomorphicCubic.exists_induction_of_agrees
#print axioms GL3LLC.AutomorphicCubic.extract_adapted
#print axioms GL3LLC.AutomorphicCubic.adapted_exhaustion
assert_no_sorry GL3LLC.AutomorphicCubic.adapted_supercuspidal
assert_no_sorry GL3LLC.AutomorphicCubic.exists_induction_of_agrees
assert_no_sorry GL3LLC.AutomorphicCubic.extract_adapted
assert_no_sorry GL3LLC.AutomorphicCubic.adapted_exhaustion
#print axioms GL3LLC.AutomorphicCubic.unique_field_character
assert_no_sorry GL3LLC.AutomorphicCubic.unique_field_character
#print axioms GL3LLC.CubicParameter.minimal
assert_no_sorry GL3LLC.CubicParameter.minimal
#print axioms GL3LLC.CubicParameter.adapted_model
assert_no_sorry GL3LLC.CubicParameter.adapted_model
#print axioms GL3LLC.CubicParameter.swan
assert_no_sorry GL3LLC.CubicParameter.swan
#print axioms GL3LLC.CubicComparison.deep_simple
assert_no_sorry GL3LLC.CubicComparison.deep_simple
#print axioms GL3LLC.CubicParameter.deep_normal_form
assert_no_sorry GL3LLC.CubicParameter.deep_normal_form
#print axioms GL3LLC.TorusProduct.exists_occurring
assert_no_sorry GL3LLC.TorusProduct.exists_occurring
#print axioms GL3LLC.CubicEmbeddingConjugacy.exists_conjugator
assert_no_sorry GL3LLC.CubicEmbeddingConjugacy.exists_conjugator
#print axioms GL3LLC.CubicParameter.occurs_simple_of_deep
assert_no_sorry GL3LLC.CubicParameter.occurs_simple_of_deep
#print axioms GL3LLC.CubicParameter.exists_simple
assert_no_sorry GL3LLC.CubicParameter.exists_simple
#print axioms GL3LLC.CubicParameter.swan_iff
assert_no_sorry GL3LLC.CubicParameter.swan_iff
#print axioms GL3LLC.CubicParameter.minimal_cubic_types
assert_no_sorry GL3LLC.CubicParameter.minimal_cubic_types
#print axioms GL3LLC.AutomorphicCubic.adapted_dimension
assert_no_sorry GL3LLC.AutomorphicCubic.adapted_dimension
#print axioms GL3LLC.CubicComparison.strict_simple
assert_no_sorry GL3LLC.CubicComparison.strict_simple
#print axioms GL3LLC.StrictCubicKappa.Canonical.unique
assert_no_sorry GL3LLC.StrictCubicKappa.Canonical.unique
#print axioms GL3LLC.StrictCubicKappa.Canonical.trivial
assert_no_sorry GL3LLC.StrictCubicKappa.Canonical.trivial
#print axioms GL3LLC.CubicParameter.strict_discrepancy
assert_no_sorry GL3LLC.CubicParameter.strict_discrepancy
#print axioms GL3LLC.CubicParameter.initial_normalization
assert_no_sorry GL3LLC.CubicParameter.initial_normalization
#print axioms GL3LLC.StrictMatrixUniformizer.uniformizer_powers
assert_no_sorry GL3LLC.StrictMatrixUniformizer.uniformizer_powers
#print axioms GL3LLC.CubicParameter.corrector_agreement
assert_no_sorry GL3LLC.CubicParameter.corrector_agreement
#print axioms GL3LLC.CubicParameter.perturb_normalized
assert_no_sorry GL3LLC.CubicParameter.perturb_normalized
#print axioms GL3LLC.CubicParameter.correct_one_layer
assert_no_sorry GL3LLC.CubicParameter.correct_one_layer
#print axioms GL3LLC.CubicParameter.corrected_normal_form
assert_no_sorry GL3LLC.CubicParameter.corrected_normal_form
#print axioms GL3LLC.CubicParameter.strict_normal_form
assert_no_sorry GL3LLC.CubicParameter.strict_normal_form
#print axioms GL3LLC.CubicParameter.mixed_strict
assert_no_sorry GL3LLC.CubicParameter.mixed_strict
#print axioms GL3LLC.CubicParameter.companion_change
assert_no_sorry GL3LLC.CubicParameter.companion_change
#print axioms GL3LLC.CubicParameter.depressed_trace
assert_no_sorry GL3LLC.CubicParameter.depressed_trace
#print axioms GL3LLC.CubicParameter.depressed_norm
assert_no_sorry GL3LLC.CubicParameter.depressed_norm
#print axioms GL3LLC.CubicParameter.trace_bound
assert_no_sorry GL3LLC.CubicParameter.trace_bound
#print axioms GL3LLC.CubicParameter.choose_second
assert_no_sorry GL3LLC.CubicParameter.choose_second
#print axioms GL3LLC.CubicParameter.depressed_different
assert_no_sorry GL3LLC.CubicParameter.depressed_different
#print axioms GL3LLC.CubicParameter.adapted_linear
assert_no_sorry GL3LLC.CubicParameter.adapted_linear
#print axioms GL3LLC.CubicParameter.depressed_swan
assert_no_sorry GL3LLC.CubicParameter.depressed_swan
#print axioms GL3LLC.CubicParameter.boundary_derivative_residue
assert_no_sorry GL3LLC.CubicParameter.boundary_derivative_residue
#print axioms GL3LLC.CubicParameter.boundary_quartic_action
assert_no_sorry GL3LLC.CubicParameter.boundary_quartic_action
#print axioms GL3LLC.CubicParameter.boundary_ratio_derivative
assert_no_sorry GL3LLC.CubicParameter.boundary_ratio_derivative
#print axioms GL3LLC.CubicParameter.boundary_cube_character
assert_no_sorry GL3LLC.CubicParameter.boundary_cube_character
#print axioms GL3LLC.CubicParameter.boundary_cube_principal
assert_no_sorry GL3LLC.CubicParameter.boundary_cube_principal
#print axioms GL3LLC.MinimalCubicDerivative.ord_derivative
assert_no_sorry GL3LLC.MinimalCubicDerivative.ord_derivative
#print axioms GL3LLC.BoundaryQuarticResidues.phase
assert_no_sorry GL3LLC.BoundaryQuarticResidues.phase
#print axioms GL3LLC.BoundaryCharacterExtension.exists_unique
assert_no_sorry GL3LLC.BoundaryCharacterExtension.exists_unique
#print axioms GL3LLC.CubicParameter.adapted_perturb
assert_no_sorry GL3LLC.CubicParameter.adapted_perturb
#print axioms GL3LLC.CubicParameter.trace_zero_parameter
assert_no_sorry GL3LLC.CubicParameter.trace_zero_parameter
#print axioms GL3LLC.CubicParameter.mixed_depressed
assert_no_sorry GL3LLC.CubicParameter.mixed_depressed
#print axioms GL3LLC.CubicParameter.exists_corrector_weak
assert_no_sorry GL3LLC.CubicParameter.exists_corrector_weak
#print axioms GL3LLC.CubicParameter.correction_normalizations
assert_no_sorry GL3LLC.CubicParameter.correction_normalizations
#print axioms GL3LLC.CubicParameter.correction_top_value
assert_no_sorry GL3LLC.CubicParameter.correction_top_value
#print axioms GL3LLC.CubicParameter.correction_conductor
assert_no_sorry GL3LLC.CubicParameter.correction_conductor
#print axioms GL3LLC.CubicParameter.correction_base_unit
assert_no_sorry GL3LLC.CubicParameter.correction_base_unit
#print axioms GL3LLC.CubicParameter.correction_base_principal
assert_no_sorry GL3LLC.CubicParameter.correction_base_principal
#print axioms GL3LLC.CubicParameter.normalization_at
assert_no_sorry GL3LLC.CubicParameter.normalization_at
#print axioms GL3LLC.CubicParameter.quadratic_discrepancy
assert_no_sorry GL3LLC.CubicParameter.quadratic_discrepancy
#print axioms GL3LLC.CubicParameter.layer_matrix
assert_no_sorry GL3LLC.CubicParameter.layer_matrix
#print axioms GL3LLC.CubicParameter.boundary_matching_uniformizer
assert_no_sorry GL3LLC.CubicParameter.boundary_matching_uniformizer
#print axioms GL3LLC.CubicParameter.boundary_cross_trace
assert_no_sorry GL3LLC.CubicParameter.boundary_cross_trace
#print axioms GL3LLC.CubicParameter.lift_principalProduct
assert_no_sorry GL3LLC.CubicParameter.lift_principalProduct
#print axioms GL3LLC.CubicParameter.boundary_error_digit
assert_no_sorry GL3LLC.CubicParameter.boundary_error_digit
#print axioms GL3LLC.CubicParameter.boundary_top_representative
assert_no_sorry GL3LLC.CubicParameter.boundary_top_representative
#print axioms GL3LLC.CubicParameter.boundary_original_conductor
assert_no_sorry GL3LLC.CubicParameter.boundary_original_conductor
#print axioms GL3LLC.CubicParameter.initial_cube
assert_no_sorry GL3LLC.CubicParameter.initial_cube
#print axioms GL3LLC.CubicParameter.boundary_corrected_iff
assert_no_sorry GL3LLC.CubicParameter.boundary_corrected_iff
#print axioms GL3LLC.CubicParameter.model_scalar_action
assert_no_sorry GL3LLC.CubicParameter.model_scalar_action
#print axioms GL3LLC.CubicParameter.boundary_different_stability
assert_no_sorry GL3LLC.CubicParameter.boundary_different_stability
#print axioms GL3LLC.CubicParameter.boundary_norm_scalar
assert_no_sorry GL3LLC.CubicParameter.boundary_norm_scalar
#print axioms GL3LLC.CubicParameter.boundary_ratio_residue
assert_no_sorry GL3LLC.CubicParameter.boundary_ratio_residue
#print axioms GL3LLC.CubicParameter.boundary_general_cube_phase
assert_no_sorry GL3LLC.CubicParameter.boundary_general_cube_phase
#print axioms GL3LLC.CubicParameter.boundary_general_ratio
assert_no_sorry GL3LLC.CubicParameter.boundary_general_ratio
#print axioms GL3LLC.CubicParameter.boundary_low_twist
assert_no_sorry GL3LLC.CubicParameter.boundary_low_twist
#print axioms GL3LLC.CubicParameter.boundary_high_twist
assert_no_sorry GL3LLC.CubicParameter.boundary_high_twist
#print axioms GL3LLC.CubicWeil.boundary_conductor
assert_no_sorry GL3LLC.CubicWeil.boundary_conductor
#print axioms GL3LLC.CubicParameter.boundary_parameter
assert_no_sorry GL3LLC.CubicParameter.boundary_parameter
#print axioms GL3LLC.CubicParameter.transport_corrected
assert_no_sorry GL3LLC.CubicParameter.transport_corrected
#print axioms GL3LLC.CubicParameter.boundary_top_action
assert_no_sorry GL3LLC.CubicParameter.boundary_top_action
#print axioms GL3LLC.CubicParameter.boundary_linear
assert_no_sorry GL3LLC.CubicParameter.boundary_linear
#print axioms GL3LLC.CubicParameter.boundary_lift
assert_no_sorry GL3LLC.CubicParameter.boundary_lift
#print axioms GL3LLC.CubicParameter.initial_lift
assert_no_sorry GL3LLC.CubicParameter.initial_lift
#print axioms GL3LLC.CubicWeil.boundary_twistConductors
assert_no_sorry GL3LLC.CubicWeil.boundary_twistConductors
#print axioms GL3LLC.CubicWeil.boundary_weil
assert_no_sorry GL3LLC.CubicWeil.boundary_weil
#print axioms GL3LLC.CubicParameter.boundary_values_weil
assert_no_sorry GL3LLC.CubicParameter.boundary_values_weil
#print axioms GL3LLC.CubicParameter.boundary_initial_character
assert_no_sorry GL3LLC.CubicParameter.boundary_initial_character
#print axioms GL3LLC.CubicParameter.boundary_coefficient
assert_no_sorry GL3LLC.CubicParameter.boundary_coefficient
#print axioms GL3LLC.CubicParameter.boundary_leading_gauss
assert_no_sorry GL3LLC.CubicParameter.boundary_leading_gauss
#print axioms GL3LLC.CubicParameter.boundary_derivative_stability
assert_no_sorry GL3LLC.CubicParameter.boundary_derivative_stability
#print axioms GL3LLC.CubicParameter.boundary_full_character
assert_no_sorry GL3LLC.CubicParameter.boundary_full_character
#print axioms GL3LLC.CubicParameter.boundary_stationary_phase
assert_no_sorry GL3LLC.CubicParameter.boundary_stationary_phase
#print axioms GL3LLC.CubicParameter.normalized_lift
assert_no_sorry GL3LLC.CubicParameter.normalized_lift
#print axioms GL3LLC.CubicParameter.boundary_one_layer
assert_no_sorry GL3LLC.CubicParameter.boundary_one_layer
#print axioms GL3LLC.CubicParameter.boundary_descent
assert_no_sorry GL3LLC.CubicParameter.boundary_descent
#print axioms GL3LLC.CubicParameter.boundary_stationary_sum
assert_no_sorry GL3LLC.CubicParameter.boundary_stationary_sum
#print axioms GL3LLC.CubicParameter.boundary_stationary_cancel
assert_no_sorry GL3LLC.CubicParameter.boundary_stationary_cancel
#print axioms GL3LLC.CubicParameter.boundary_weil_formulas
assert_no_sorry GL3LLC.CubicParameter.boundary_weil_formulas
#print axioms GL3LLC.CubicParameter.boundary_normalized_character
assert_no_sorry GL3LLC.CubicParameter.boundary_normalized_character
#print axioms GL3LLC.CubicParameter.mixed_boundary
assert_no_sorry GL3LLC.CubicParameter.mixed_boundary
#print axioms GL3LLC.CubicParameter.mixed_reduction
assert_no_sorry GL3LLC.CubicParameter.mixed_reduction
#print axioms GL3LLC.CubicParameter.high_norm_ratio
assert_no_sorry GL3LLC.CubicParameter.high_norm_ratio
#print axioms GL3LLC.CubicParameter.high_character_value
assert_no_sorry GL3LLC.CubicParameter.high_character_value
#print axioms GL3LLC.BoundaryQuarticFrobenius.four_roots
assert_no_sorry GL3LLC.BoundaryQuarticFrobenius.four_roots
#print axioms GL3LLC.BoundaryQuarticFrobenius.frobenius_pair
assert_no_sorry GL3LLC.BoundaryQuarticFrobenius.frobenius_pair
#print axioms GL3LLC.BoundaryQuarticFrobenius.factorization
assert_no_sorry GL3LLC.BoundaryQuarticFrobenius.factorization
#print axioms GL3LLC.BoundaryArtinSchreier.rootEquiv
assert_no_sorry GL3LLC.BoundaryArtinSchreier.rootEquiv
#print axioms GL3LLC.BoundaryArtinSchreier.rootEquiv_apply
assert_no_sorry GL3LLC.BoundaryArtinSchreier.rootEquiv_apply
#print axioms GL3LLC.BoundaryArtinSchreier.rootEquiv_symm_apply
assert_no_sorry GL3LLC.BoundaryArtinSchreier.rootEquiv_symm_apply
#print axioms GL3LLC.BoundaryArtinSchreier.exists_solution_iff_trace
assert_no_sorry GL3LLC.BoundaryArtinSchreier.exists_solution_iff_trace
#print axioms GL3LLC.BoundaryArtinSchreier.standard_phase_iff_trace
assert_no_sorry GL3LLC.BoundaryArtinSchreier.standard_phase_iff_trace
#print axioms GL3LLC.BoundaryArtinSchreier.solution_card_iff_trace
assert_no_sorry GL3LLC.BoundaryArtinSchreier.solution_card_iff_trace
#print axioms GL3LLC.BoundaryArtinSchreier.splits_iff_trace
assert_no_sorry GL3LLC.BoundaryArtinSchreier.splits_iff_trace
#print axioms GL3LLC.BoundaryArtinSchreier.splits_iff_phase
assert_no_sorry GL3LLC.BoundaryArtinSchreier.splits_iff_phase
#print axioms GL3LLC.BoundaryArtinSchreier.splits_iff_other_root
assert_no_sorry GL3LLC.BoundaryArtinSchreier.splits_iff_other_root
#print axioms GL3LLC.BoundaryArtinSchreier.splits_iff_phase_mul
assert_no_sorry GL3LLC.BoundaryArtinSchreier.splits_iff_phase_mul
#print axioms GL3LLC.CubicParameter.correction_cube
assert_no_sorry GL3LLC.CubicParameter.correction_cube
#print axioms GL3LLC.CubicParameter.correction_norm_uniformizer
assert_no_sorry GL3LLC.CubicParameter.correction_norm_uniformizer
#print axioms GL3LLC.CubicParameter.boundary_norm_correction_value
assert_no_sorry GL3LLC.CubicParameter.boundary_norm_correction_value
#print axioms GL3LLC.CubicParameter.high_automorphic_at
assert_no_sorry GL3LLC.CubicParameter.high_automorphic_at
#print axioms GL3LLC.CubicParameter.high_automorphic
assert_no_sorry GL3LLC.CubicParameter.high_automorphic
#print axioms GL3LLC.CyclicCubicDerivative.cube
assert_no_sorry GL3LLC.CyclicCubicDerivative.cube
#print axioms GL3LLC.CyclicCubicDerivative.moves_uniformizer
assert_no_sorry GL3LLC.CyclicCubicDerivative.moves_uniformizer
#print axioms GL3LLC.CyclicCubicDerivative.factorization
assert_no_sorry GL3LLC.CyclicCubicDerivative.factorization
#print axioms GL3LLC.CyclicCubicDerivative.derivative
assert_no_sorry GL3LLC.CyclicCubicDerivative.derivative
#print axioms GL3LLC.CyclicCubicDerivative.exists_break
assert_no_sorry GL3LLC.CyclicCubicDerivative.exists_break
#print axioms GL3LLC.CyclicCubicVariation.unit_digit
assert_no_sorry GL3LLC.CyclicCubicVariation.unit_digit
#print axioms GL3LLC.CyclicCubicVariation.digit_unique
assert_no_sorry GL3LLC.CyclicCubicVariation.digit_unique
#print axioms GL3LLC.CyclicCubicVariation.difference
assert_no_sorry GL3LLC.CyclicCubicVariation.difference
#print axioms GL3LLC.CyclicCubicVariation.unit_difference
assert_no_sorry GL3LLC.CyclicCubicVariation.unit_difference
#print axioms GL3LLC.CyclicCubicVariation.unit_quotient
assert_no_sorry GL3LLC.CyclicCubicVariation.unit_quotient
#print axioms GL3LLC.CyclicCubicVariation.principal_quotient
assert_no_sorry GL3LLC.CyclicCubicVariation.principal_quotient
#print axioms GL3LLC.CyclicCubicVariation.double_quotient
assert_no_sorry GL3LLC.CyclicCubicVariation.double_quotient
#print axioms GL3LLC.CyclicCubicVariation.exists_digit
assert_no_sorry GL3LLC.CyclicCubicVariation.exists_digit
#print axioms GL3LLC.CyclicCubicVariation.conjugate_digit
assert_no_sorry GL3LLC.CyclicCubicVariation.conjugate_digit
#print axioms GL3LLC.CyclicCubicVariation.quotient_digit
assert_no_sorry GL3LLC.CyclicCubicVariation.quotient_digit
#print axioms GL3LLC.CyclicCubicVariation.double_digit
assert_no_sorry GL3LLC.CyclicCubicVariation.double_digit
#print axioms GL3LLC.CyclicCubicQuotient.units_continuous
assert_no_sorry GL3LLC.CyclicCubicQuotient.units_continuous
#print axioms GL3LLC.CyclicCubicQuotient.quotient
assert_no_sorry GL3LLC.CyclicCubicQuotient.quotient
#print axioms GL3LLC.CyclicCubicQuotient.quotient_apply
assert_no_sorry GL3LLC.CyclicCubicQuotient.quotient_apply
#print axioms GL3LLC.CyclicCubicQuotient.quotient_eq
assert_no_sorry GL3LLC.CyclicCubicQuotient.quotient_eq
#print axioms GL3LLC.CyclicCubicQuotient.second_unramified
assert_no_sorry GL3LLC.CyclicCubicQuotient.second_unramified
#print axioms GL3LLC.CyclicCubicQuotient.second_eq_one_iff
assert_no_sorry GL3LLC.CyclicCubicQuotient.second_eq_one_iff
#print axioms GL3LLC.CyclicCubicQuotient.second_uniformizer
assert_no_sorry GL3LLC.CyclicCubicQuotient.second_uniformizer
#print axioms GL3LLC.CyclicCubicQuotient.exists_second_uniformizer
assert_no_sorry GL3LLC.CyclicCubicQuotient.exists_second_uniformizer
#print axioms GL3LLC.CyclicCubicQuotient.second_invariant
assert_no_sorry GL3LLC.CyclicCubicQuotient.second_invariant
#print axioms GL3LLC.CyclicCubicQuotient.second_cube
assert_no_sorry GL3LLC.CyclicCubicQuotient.second_cube
#print axioms GL3LLC.CyclicCubicQuotient.quotient_cube
assert_no_sorry GL3LLC.CyclicCubicQuotient.quotient_cube
#print axioms GL3LLC.CyclicCubicQuotient.quotient_conductor
assert_no_sorry GL3LLC.CyclicCubicQuotient.quotient_conductor
#print axioms GL3LLC.CyclicCubicQuotient.quotient_ne_one
assert_no_sorry GL3LLC.CyclicCubicQuotient.quotient_ne_one
#print axioms GL3LLC.CubicParameter.cyclic_derivative_digit
assert_no_sorry GL3LLC.CubicParameter.cyclic_derivative_digit
#print axioms GL3LLC.CubicParameter.boundary_inducing_digit
assert_no_sorry GL3LLC.CubicParameter.boundary_inducing_digit
#print axioms GL3LLC.CubicParameter.cyclic_break
assert_no_sorry GL3LLC.CubicParameter.cyclic_break
#print axioms GL3LLC.MonomialInduction.Frame.cyclic_selfTwists
assert_no_sorry GL3LLC.MonomialInduction.Frame.cyclic_selfTwists
#print axioms GL3LLC.MonomialInduction.Frame.cyclic_selfTwist_card
assert_no_sorry GL3LLC.MonomialInduction.Frame.cyclic_selfTwist_card
#print axioms GL3LLC.CubicEmbeddingRepresentation.permutationSign_eq_one_of_odd
assert_no_sorry GL3LLC.CubicEmbeddingRepresentation.permutationSign_eq_one_of_odd
#print axioms GL3LLC.LocalWeil.permutationSign_points_of_odd
assert_no_sorry GL3LLC.LocalWeil.permutationSign_points_of_odd
#print axioms GL3LLC.CyclicHighNorm.trace_norm_bounds
assert_no_sorry GL3LLC.CyclicHighNorm.trace_norm_bounds
#print axioms GL3LLC.CyclicHighNorm.norm_error
assert_no_sorry GL3LLC.CyclicHighNorm.norm_error
#print axioms GL3LLC.CyclicHighNorm.linearization
assert_no_sorry GL3LLC.CyclicHighNorm.linearization
#print axioms GL3LLC.CyclicHighNorm.high_norm
assert_no_sorry GL3LLC.CyclicHighNorm.high_norm
#print axioms GL3LLC.DeligneHenniart.exists_coefficient
assert_no_sorry GL3LLC.DeligneHenniart.exists_coefficient
#print axioms GL3LLC.DeligneHenniart.truncated
assert_no_sorry GL3LLC.DeligneHenniart.truncated
#print axioms GL3LLC.DeligneHenniart.coefficient_value
assert_no_sorry GL3LLC.DeligneHenniart.coefficient_value
#print axioms GL3LLC.TameHighNorm.coefficient_eq_esymm
assert_no_sorry GL3LLC.TameHighNorm.coefficient_eq_esymm
#print axioms GL3LLC.TameHighNorm.coefficient_bound
assert_no_sorry GL3LLC.TameHighNorm.coefficient_bound
#print axioms GL3LLC.TameHighNorm.norm_bounds
assert_no_sorry GL3LLC.TameHighNorm.norm_bounds
#print axioms GL3LLC.TameHighNorm.linearization
assert_no_sorry GL3LLC.TameHighNorm.linearization
#print axioms GL3LLC.TameHighNorm.high_norm
assert_no_sorry GL3LLC.TameHighNorm.high_norm
#print axioms GL3LLC.TameHighCoefficient.trace_image_zero
assert_no_sorry GL3LLC.TameHighCoefficient.trace_image_zero
#print axioms GL3LLC.TameHighCoefficient.trace_conductor
assert_no_sorry GL3LLC.TameHighCoefficient.trace_conductor
#print axioms GL3LLC.TameHighCoefficient.exists_pullback
assert_no_sorry GL3LLC.TameHighCoefficient.exists_pullback
#print axioms GL3LLC.TameHighCoefficient.trace_trans
assert_no_sorry GL3LLC.TameHighCoefficient.trace_trans
#print axioms GL3LLC.TameHighCoefficient.compNorm_trans
assert_no_sorry GL3LLC.TameHighCoefficient.compNorm_trans
#print axioms GL3LLC.DeligneHenniart.high_line
assert_no_sorry GL3LLC.DeligneHenniart.high_line
#print axioms GL3LLC.CyclicHighNorm.twist_epsilon
assert_no_sorry GL3LLC.CyclicHighNorm.twist_epsilon
#print axioms GL3LLC.LocalWeil.inclusion_conjugation
assert_no_sorry GL3LLC.LocalWeil.inclusion_conjugation
#print axioms GL3LLC.LocalWeil.determinant_induced_of_odd
assert_no_sorry GL3LLC.LocalWeil.determinant_induced_of_odd
#print axioms GL3LLC.CubicInductionConstant.discriminantDet_eq_one_of_odd
assert_no_sorry GL3LLC.CubicInductionConstant.discriminantDet_eq_one_of_odd
#print axioms GL3LLC.CubicWeil.sigma_eq_induced_of_odd
assert_no_sorry GL3LLC.CubicWeil.sigma_eq_induced_of_odd
#print axioms GL3LLC.CubicParameter.cyclic_second_phase
assert_no_sorry GL3LLC.CubicParameter.cyclic_second_phase
#print axioms GL3LLC.CyclicHighNorm.induced_ratio
assert_no_sorry GL3LLC.CyclicHighNorm.induced_ratio
#print axioms GL3LLC.LocalWeil.conjugation_lift
assert_no_sorry GL3LLC.LocalWeil.conjugation_lift
#print axioms GL3LLC.LocalWeil.nine_of_invariant
assert_no_sorry GL3LLC.LocalWeil.nine_of_invariant
#print axioms GL3LLC.LocalWeil.cyclic_nine
assert_no_sorry GL3LLC.LocalWeil.cyclic_nine
#print axioms GL3LLC.CubicParameter.boundary_cyclic_splitting
assert_no_sorry GL3LLC.CubicParameter.boundary_cyclic_splitting
#print axioms GL3LLC.CubicParameter.boundary_quartic_frobenius
assert_no_sorry GL3LLC.CubicParameter.boundary_quartic_frobenius
#print axioms GL3LLC.LocalWeil.lower_card_le
assert_no_sorry GL3LLC.LocalWeil.lower_card_le
#print axioms GL3LLC.LocalWeil.cubic_permutation_bound
assert_no_sorry GL3LLC.LocalWeil.cubic_permutation_bound
#print axioms GL3LLC.LocalWeil.cubic_lower_residueDegree
assert_no_sorry GL3LLC.LocalWeil.cubic_lower_residueDegree
#print axioms GL3LLC.LocalWeil.cubic_break_derivative
assert_no_sorry GL3LLC.LocalWeil.cubic_break_derivative
#print axioms GL3LLC.LocalWeil.cubic_break_different
assert_no_sorry GL3LLC.LocalWeil.cubic_break_different
#print axioms GL3LLC.HighTwistDescentScalar.ratio_pow
assert_no_sorry GL3LLC.HighTwistDescentScalar.ratio_pow
#print axioms GL3LLC.HighTwistDescentScalar.descend
assert_no_sorry GL3LLC.HighTwistDescentScalar.descend
#print axioms GL3LLC.CompactInducedLine.IsInduced.of_equiv
assert_no_sorry GL3LLC.CompactInducedLine.IsInduced.of_equiv
#print axioms GL3LLC.CubicParameter.self_twist_model
assert_no_sorry GL3LLC.CubicParameter.self_twist_model
#print axioms GL3LLC.CubicParameter.self_twist_cube
assert_no_sorry GL3LLC.CubicParameter.self_twist_cube
#print axioms GL3LLC.CubicParameter.tame_cubic_unramified
assert_no_sorry GL3LLC.CubicParameter.tame_cubic_unramified
#print axioms GL3LLC.CubicParameter.depressed_norm_linear
assert_no_sorry GL3LLC.CubicParameter.depressed_norm_linear
#print axioms GL3LLC.CubicParameter.depressed_norm_quadratic
assert_no_sorry GL3LLC.CubicParameter.depressed_norm_quadratic
#print axioms GL3LLC.CubicParameter.shift_scalar_order
assert_no_sorry GL3LLC.CubicParameter.shift_scalar_order
#print axioms GL3LLC.CubicParameter.shift_relation
assert_no_sorry GL3LLC.CubicParameter.shift_relation
#print axioms GL3LLC.CubicParameter.shift_bound
assert_no_sorry GL3LLC.CubicParameter.shift_bound
#print axioms GL3LLC.CubicParameter.negative_shift_error
assert_no_sorry GL3LLC.CubicParameter.negative_shift_error
#print axioms GL3LLC.AutomorphicLowNorm.norm_error
assert_no_sorry GL3LLC.AutomorphicLowNorm.norm_error
#print axioms GL3LLC.AutomorphicLowNorm.norm_mem
assert_no_sorry GL3LLC.AutomorphicLowNorm.norm_mem
#print axioms GL3LLC.AutomorphicLowNorm.norm_digit
assert_no_sorry GL3LLC.AutomorphicLowNorm.norm_digit
#print axioms GL3LLC.AutomorphicLowNorm.exists_norm_congruent
assert_no_sorry GL3LLC.AutomorphicLowNorm.exists_norm_congruent
#print axioms GL3LLC.AutomorphicLowNorm.low_norm
assert_no_sorry GL3LLC.AutomorphicLowNorm.low_norm
#print axioms GL3LLC.AutomorphicLeadingRoot.frobenius_duality
assert_no_sorry GL3LLC.AutomorphicLeadingRoot.frobenius_duality
#print axioms GL3LLC.AutomorphicLeadingRoot.residue_root
assert_no_sorry GL3LLC.AutomorphicLeadingRoot.residue_root
#print axioms GL3LLC.AutomorphicLeadingRoot.leading_root
assert_no_sorry GL3LLC.AutomorphicLeadingRoot.leading_root
#print axioms GL3LLC.AutomorphicRootBound.digit_eq_iff
assert_no_sorry GL3LLC.AutomorphicRootBound.digit_eq_iff
#print axioms GL3LLC.AutomorphicRootBound.eq_iff_digit_eq
assert_no_sorry GL3LLC.AutomorphicRootBound.eq_iff_digit_eq
#print axioms GL3LLC.AutomorphicRootBound.card_le_nine
assert_no_sorry GL3LLC.AutomorphicRootBound.card_le_nine
#print axioms GL3LLC.CubicParameter.self_twist_upper
assert_no_sorry GL3LLC.CubicParameter.self_twist_upper
#print axioms GL3LLC.CubicParameter.self_twist_norm
assert_no_sorry GL3LLC.CubicParameter.self_twist_norm
#print axioms GL3LLC.CubicParameter.self_twist_range
assert_no_sorry GL3LLC.CubicParameter.self_twist_range
#print axioms GL3LLC.LocalWeil.small_inclusion
assert_no_sorry GL3LLC.LocalWeil.small_inclusion
#print axioms GL3LLC.LocalWeil.smooth_restrict
assert_no_sorry GL3LLC.LocalWeil.smooth_restrict
#print axioms GL3LLC.LocalWeil.determinant_restrict
assert_no_sorry GL3LLC.LocalWeil.determinant_restrict
#print axioms GL3LLC.LocalWeil.determinant_restrict_iso
assert_no_sorry GL3LLC.LocalWeil.determinant_restrict_iso
#print axioms GL3LLC.LocalWeil.determinant_restrict_norm
assert_no_sorry GL3LLC.LocalWeil.determinant_restrict_norm
#print axioms GL3LLC.LocalWeil.determinant_restrict_base
assert_no_sorry GL3LLC.LocalWeil.determinant_restrict_base
#print axioms GL3LLC.LocalWeil.restrict_twist
assert_no_sorry GL3LLC.LocalWeil.restrict_twist
#print axioms GL3LLC.LocalWeil.restrict_twist_iso
assert_no_sorry GL3LLC.LocalWeil.restrict_twist_iso
#print axioms GL3LLC.LocalWeil.determinant_restrict_twist_iso
assert_no_sorry GL3LLC.LocalWeil.determinant_restrict_twist_iso
#print axioms GL3LLC.LocalWeil.finrank_permutationTensor
assert_no_sorry GL3LLC.LocalWeil.finrank_permutationTensor
#print axioms GL3LLC.LocalWeil.smooth_permutationTensor
assert_no_sorry GL3LLC.LocalWeil.smooth_permutationTensor
#print axioms GL3LLC.LocalWeil.finrank_vectorInduced
assert_no_sorry GL3LLC.LocalWeil.finrank_vectorInduced
#print axioms GL3LLC.LocalWeil.smooth_vectorInduced
assert_no_sorry GL3LLC.LocalWeil.smooth_vectorInduced
#print axioms GL3LLC.LocalWeil.projection_formula
assert_no_sorry GL3LLC.LocalWeil.projection_formula
#print axioms GL3LLC.LocalWeil.determinant_lift
assert_no_sorry GL3LLC.LocalWeil.determinant_lift
#print axioms GL3LLC.LocalWeil.permutation_determinant_sq
assert_no_sorry GL3LLC.LocalWeil.permutation_determinant_sq
#print axioms GL3LLC.LocalWeil.no_wild_fixed
assert_no_sorry GL3LLC.LocalWeil.no_wild_fixed
#print axioms GL3LLC.LocalWeil.epsilon_vector_induced
assert_no_sorry GL3LLC.LocalWeil.epsilon_vector_induced
#print axioms GL3LLC.LocalWeil.wild_fixes_points
assert_no_sorry GL3LLC.LocalWeil.wild_fixes_points
#print axioms GL3LLC.LocalWeil.restriction_square
assert_no_sorry GL3LLC.LocalWeil.restriction_square
#print axioms GL3LLC.LocalWeil.restriction_line_square
assert_no_sorry GL3LLC.LocalWeil.restriction_line_square
#print axioms GL3LLC.LocalWeil.permutation_high
assert_no_sorry GL3LLC.LocalWeil.permutation_high
#print axioms GL3LLC.LocalWeil.high_ratio_primary
assert_no_sorry GL3LLC.LocalWeil.high_ratio_primary
#print axioms GL3LLC.LocalWeil.high_twist_descent
assert_no_sorry GL3LLC.LocalWeil.high_twist_descent
#print axioms GL3LLC.LocalWeil.high_weil_at
assert_no_sorry GL3LLC.LocalWeil.high_weil_at
#print axioms GL3LLC.LocalWeil.high_weil
assert_no_sorry GL3LLC.LocalWeil.high_weil
#print axioms GL3LLC.LocalWeil.cyclic_equality_high
assert_no_sorry GL3LLC.LocalWeil.cyclic_equality_high
#print axioms GL3LLC.CyclicHighNorm.cyclic_induced_high
assert_no_sorry GL3LLC.CyclicHighNorm.cyclic_induced_high
#print axioms GL3LLC.CubicParameter.shift_character
assert_no_sorry GL3LLC.CubicParameter.shift_character
#print axioms GL3LLC.CubicParameter.shift_character_iff
assert_no_sorry GL3LLC.CubicParameter.shift_character_iff
#print axioms GL3LLC.CubicParameter.unit_conj_layers
assert_no_sorry GL3LLC.CubicParameter.unit_conj_layers
#print axioms GL3LLC.CubicParameter.unit_conj_U
assert_no_sorry GL3LLC.CubicParameter.unit_conj_U
#print axioms GL3LLC.CubicParameter.unit_layer
assert_no_sorry GL3LLC.CubicParameter.unit_layer
#print axioms GL3LLC.CubicParameter.shift_normalizes
assert_no_sorry GL3LLC.CubicParameter.shift_normalizes
#print axioms GL3LLC.CubicParameter.matrix_depth
assert_no_sorry GL3LLC.CubicParameter.matrix_depth
#print axioms GL3LLC.CubicParameter.translationBasis_apply
assert_no_sorry GL3LLC.CubicParameter.translationBasis_apply
#print axioms GL3LLC.CubicParameter.translate_pow
assert_no_sorry GL3LLC.CubicParameter.translate_pow
#print axioms GL3LLC.CubicParameter.translate_add
assert_no_sorry GL3LLC.CubicParameter.translate_add
#print axioms GL3LLC.CubicParameter.translate_matrix
assert_no_sorry GL3LLC.CubicParameter.translate_matrix
#print axioms GL3LLC.CubicParameter.translation_inv
assert_no_sorry GL3LLC.CubicParameter.translation_inv
#print axioms GL3LLC.CubicParameter.translation_add
assert_no_sorry GL3LLC.CubicParameter.translation_add
#print axioms GL3LLC.CubicParameter.translate_sub_mem
assert_no_sorry GL3LLC.CubicParameter.translate_sub_mem
#print axioms GL3LLC.CubicParameter.translation_depth
assert_no_sorry GL3LLC.CubicParameter.translation_depth
#print axioms GL3LLC.CubicParameter.translation_error
assert_no_sorry GL3LLC.CubicParameter.translation_error
#print axioms GL3LLC.CubicParameter.translation_error_depth
assert_no_sorry GL3LLC.CubicParameter.translation_error_depth
#print axioms GL3LLC.CubicParameter.translation_beta_matrix
assert_no_sorry GL3LLC.CubicParameter.translation_beta_matrix
#print axioms GL3LLC.CubicParameter.translation_test_trace
assert_no_sorry GL3LLC.CubicParameter.translation_test_trace
#print axioms GL3LLC.CubicParameter.test_depth
assert_no_sorry GL3LLC.CubicParameter.test_depth
#print axioms GL3LLC.CubicParameter.test_norm_phase
assert_no_sorry GL3LLC.CubicParameter.test_norm_phase
#print axioms GL3LLC.CubicParameter.test_norm
assert_no_sorry GL3LLC.CubicParameter.test_norm
#print axioms GL3LLC.CubicParameter.self_twist_intertwines
assert_no_sorry GL3LLC.CubicParameter.self_twist_intertwines
#print axioms GL3LLC.CubicParameter.translated_displacement
assert_no_sorry GL3LLC.CubicParameter.translated_displacement
#print axioms GL3LLC.CubicParameter.translated_phase_trivial
assert_no_sorry GL3LLC.CubicParameter.translated_phase_trivial
#print axioms GL3LLC.CubicParameter.translated_phase
assert_no_sorry GL3LLC.CubicParameter.translated_phase
#print axioms GL3LLC.CubicParameter.second_bound
assert_no_sorry GL3LLC.CubicParameter.second_bound
#print axioms GL3LLC.CompactInducedLine.IntertwinesPair.conjugate
assert_no_sorry GL3LLC.CompactInducedLine.IntertwinesPair.conjugate
#print axioms GL3LLC.AutomorphicSelfTwist.inverse_equiv
assert_no_sorry GL3LLC.AutomorphicSelfTwist.inverse_equiv
#print axioms GL3LLC.AutomorphicSelfTwist.mem_X
assert_no_sorry GL3LLC.AutomorphicSelfTwist.mem_X
#print axioms GL3LLC.AutomorphicSelfTwist.coe_X
assert_no_sorry GL3LLC.AutomorphicSelfTwist.coe_X
#print axioms GL3LLC.AutomorphicSelfTwist.conductor
assert_no_sorry GL3LLC.AutomorphicSelfTwist.conductor
#print axioms GL3LLC.AutomorphicSelfTwist.eq_iff_digit_eq
assert_no_sorry GL3LLC.AutomorphicSelfTwist.eq_iff_digit_eq
#print axioms GL3LLC.AutomorphicSelfTwist.eq_iff_leading_eq
assert_no_sorry GL3LLC.AutomorphicSelfTwist.eq_iff_leading_eq
#print axioms GL3LLC.AutomorphicSelfTwist.card_le_nine
assert_no_sorry GL3LLC.AutomorphicSelfTwist.card_le_nine
#print axioms GL3LLC.AutomorphicSelfTwist.selfTwistingCharacters_bound
assert_no_sorry GL3LLC.AutomorphicSelfTwist.selfTwistingCharacters_bound
#print axioms GL3LLC.BoundaryOcticOrder.octic_monic
assert_no_sorry GL3LLC.BoundaryOcticOrder.octic_monic
#print axioms GL3LLC.BoundaryOcticOrder.octic_natDegree
assert_no_sorry GL3LLC.BoundaryOcticOrder.octic_natDegree
#print axioms GL3LLC.BoundaryOcticOrder.mem_rootSet_iff
assert_no_sorry GL3LLC.BoundaryOcticOrder.mem_rootSet_iff
#print axioms GL3LLC.BoundaryOcticOrder.constant_order
assert_no_sorry GL3LLC.BoundaryOcticOrder.constant_order
#print axioms GL3LLC.BoundaryOcticOrder.root_order
assert_no_sorry GL3LLC.BoundaryOcticOrder.root_order
#print axioms GL3LLC.BoundaryOcticOrder.root_unique
assert_no_sorry GL3LLC.BoundaryOcticOrder.root_unique
#print axioms GL3LLC.BoundaryOcticOrder.separable
assert_no_sorry GL3LLC.BoundaryOcticOrder.separable
#print axioms GL3LLC.BoundaryOcticZero.exists_generator
assert_no_sorry GL3LLC.BoundaryOcticZero.exists_generator
#print axioms GL3LLC.BoundaryOcticZero.degree_dvd_eight
assert_no_sorry GL3LLC.BoundaryOcticZero.degree_dvd_eight
#print axioms GL3LLC.BoundaryOcticZero.degree_and_ramification
assert_no_sorry GL3LLC.BoundaryOcticZero.degree_and_ramification
#print axioms GL3LLC.BoundaryOcticZero.four_dvd_ramification_mul
assert_no_sorry GL3LLC.BoundaryOcticZero.four_dvd_ramification_mul
#print axioms GL3LLC.BoundaryOcticRatios.frobenius_pair
assert_no_sorry GL3LLC.BoundaryOcticRatios.frobenius_pair
#print axioms GL3LLC.BoundaryOcticRatios.pair_identity
assert_no_sorry GL3LLC.BoundaryOcticRatios.pair_identity
#print axioms GL3LLC.BoundaryOcticRatios.ratio_sign
assert_no_sorry GL3LLC.BoundaryOcticRatios.ratio_sign
#print axioms GL3LLC.BoundaryOcticRatios.ratio_fixed
assert_no_sorry GL3LLC.BoundaryOcticRatios.ratio_fixed
#print axioms GL3LLC.BoundaryOcticRatios.ratio_swap
assert_no_sorry GL3LLC.BoundaryOcticRatios.ratio_swap
#print axioms GL3LLC.BoundaryOcticRatios.frobenius_ratio_twice
assert_no_sorry GL3LLC.BoundaryOcticRatios.frobenius_ratio_twice
#print axioms GL3LLC.BoundaryOcticRatios.frobenius_ratio_mul
assert_no_sorry GL3LLC.BoundaryOcticRatios.frobenius_ratio_mul
#print axioms GL3LLC.BoundaryOcticRatios.root_action
assert_no_sorry GL3LLC.BoundaryOcticRatios.root_action
#print axioms GL3LLC.BoundaryOcticRatios.root_twice
assert_no_sorry GL3LLC.BoundaryOcticRatios.root_twice
#print axioms GL3LLC.BoundaryOcticRatios.ratio_fixed_of_fixed
assert_no_sorry GL3LLC.BoundaryOcticRatios.ratio_fixed_of_fixed
#print axioms GL3LLC.BoundaryOcticRatios.ratio_mul_of_ne
assert_no_sorry GL3LLC.BoundaryOcticRatios.ratio_mul_of_ne
#print axioms GL3LLC.BoundaryOcticRatios.ratio_action
assert_no_sorry GL3LLC.BoundaryOcticRatios.ratio_action
#print axioms GL3LLC.BoundaryResidueAction.fixes_base
assert_no_sorry GL3LLC.BoundaryResidueAction.fixes_base
#print axioms GL3LLC.BoundaryResidueAction.action_residue
assert_no_sorry GL3LLC.BoundaryResidueAction.action_residue
#print axioms GL3LLC.BoundaryResidueAction.action_reduce
assert_no_sorry GL3LLC.BoundaryResidueAction.action_reduce
#print axioms GL3LLC.BoundaryResidueAction.action_teichmuller
assert_no_sorry GL3LLC.BoundaryResidueAction.action_teichmuller
#print axioms GL3LLC.BoundaryResidueAction.ker_action
assert_no_sorry GL3LLC.BoundaryResidueAction.ker_action
#print axioms GL3LLC.BoundaryResidueAction.descent
assert_no_sorry GL3LLC.BoundaryResidueAction.descent
#print axioms GL3LLC.BoundaryResidueAction.action_surjective
assert_no_sorry GL3LLC.BoundaryResidueAction.action_surjective
#print axioms GL3LLC.BoundaryResidueAction.exists_frobenius
assert_no_sorry GL3LLC.BoundaryResidueAction.exists_frobenius
#print axioms GL3LLC.CubicParameter.self_twist_shift
assert_no_sorry GL3LLC.CubicParameter.self_twist_shift
#print axioms GL3LLC.CubicParameter.self_twist_precision
assert_no_sorry GL3LLC.CubicParameter.self_twist_precision
#print axioms GL3LLC.CubicParameter.self_twist_normalizer
assert_no_sorry GL3LLC.CubicParameter.self_twist_normalizer
#print axioms GL3LLC.CubicParameter.translation_unit
assert_no_sorry GL3LLC.CubicParameter.translation_unit
#print axioms GL3LLC.CubicParameter.self_twist_unit_identity
assert_no_sorry GL3LLC.CubicParameter.self_twist_unit_identity
#print axioms GL3LLC.CubicParameter.self_twist_phase
assert_no_sorry GL3LLC.CubicParameter.self_twist_phase
#print axioms GL3LLC.CubicParameter.self_twist_lower
assert_no_sorry GL3LLC.CubicParameter.self_twist_lower
#print axioms GL3LLC.CubicParameter.self_twist_test
assert_no_sorry GL3LLC.CubicParameter.self_twist_test
#print axioms GL3LLC.CubicParameter.self_twist_exact
assert_no_sorry GL3LLC.CubicParameter.self_twist_exact
#print axioms GL3LLC.CubicParameter.self_twist_leading
assert_no_sorry GL3LLC.CubicParameter.self_twist_leading
#print axioms GL3LLC.CubicParameter.source_self_twist_bound
assert_no_sorry GL3LLC.CubicParameter.source_self_twist_bound
#print axioms GL3LLC.BoundaryOcticDigits.square_order
assert_no_sorry GL3LLC.BoundaryOcticDigits.square_order
#print axioms GL3LLC.BoundaryOcticDigits.ratio_order
assert_no_sorry GL3LLC.BoundaryOcticDigits.ratio_order
#print axioms GL3LLC.BoundaryOcticDigits.squareDigit_ne_zero
assert_no_sorry GL3LLC.BoundaryOcticDigits.squareDigit_ne_zero
#print axioms GL3LLC.BoundaryOcticDigits.ratioDigit_ne_zero
assert_no_sorry GL3LLC.BoundaryOcticDigits.ratioDigit_ne_zero
#print axioms GL3LLC.BoundaryOcticDigits.squareDigit_equation
assert_no_sorry GL3LLC.BoundaryOcticDigits.squareDigit_equation
#print axioms GL3LLC.BoundaryOcticDigits.ratioDigit_sq_mul
assert_no_sorry GL3LLC.BoundaryOcticDigits.ratioDigit_sq_mul
#print axioms GL3LLC.BoundaryOcticDigits.ratioDigit_mul
assert_no_sorry GL3LLC.BoundaryOcticDigits.ratioDigit_mul
#print axioms GL3LLC.BoundaryOcticDigits.ratioDigit_eq_one_iff
assert_no_sorry GL3LLC.BoundaryOcticDigits.ratioDigit_eq_one_iff
#print axioms GL3LLC.BoundaryOcticDigits.ratioDigit_eq_iff
assert_no_sorry GL3LLC.BoundaryOcticDigits.ratioDigit_eq_iff
#print axioms GL3LLC.BoundaryOcticInertia.parity
assert_no_sorry GL3LLC.BoundaryOcticInertia.parity
#print axioms GL3LLC.BoundaryOcticGalois.crossed_four
assert_no_sorry GL3LLC.BoundaryOcticGalois.crossed_four
#print axioms GL3LLC.BoundaryOcticGalois.root_conjugate
assert_no_sorry GL3LLC.BoundaryOcticGalois.root_conjugate
#print axioms GL3LLC.BoundaryOcticGalois.exists_root
assert_no_sorry GL3LLC.BoundaryOcticGalois.exists_root
#print axioms GL3LLC.BoundaryOcticGalois.square_action
assert_no_sorry GL3LLC.BoundaryOcticGalois.square_action
#print axioms GL3LLC.BoundaryOcticGalois.ratio_transport
assert_no_sorry GL3LLC.BoundaryOcticGalois.ratio_transport
#print axioms GL3LLC.BoundaryOcticGalois.ratio_mul
assert_no_sorry GL3LLC.BoundaryOcticGalois.ratio_mul
#print axioms GL3LLC.BoundaryOcticGalois.ratio_sq
assert_no_sorry GL3LLC.BoundaryOcticGalois.ratio_sq
#print axioms GL3LLC.BoundaryOcticGalois.ratio_neg
assert_no_sorry GL3LLC.BoundaryOcticGalois.ratio_neg
#print axioms GL3LLC.BoundaryOcticGalois.ratio_kernel
assert_no_sorry GL3LLC.BoundaryOcticGalois.ratio_kernel
#print axioms GL3LLC.BoundaryOcticGalois.cyclic_four
assert_no_sorry GL3LLC.BoundaryOcticGalois.cyclic_four
#print axioms GL3LLC.BoundaryOctic.residue_three
assert_no_sorry GL3LLC.BoundaryOctic.residue_three
#print axioms GL3LLC.BoundaryOctic.degree_bounds
assert_no_sorry GL3LLC.BoundaryOctic.degree_bounds
#print axioms GL3LLC.BoundaryOctic.boundary_tame_splitting
assert_no_sorry GL3LLC.BoundaryOctic.boundary_tame_splitting
#print axioms GL3LLC.BoundaryOcticLines.same_line_iff
assert_no_sorry GL3LLC.BoundaryOcticLines.same_line_iff
#print axioms GL3LLC.BoundaryOcticLines.quartic_separable
assert_no_sorry GL3LLC.BoundaryOcticLines.quartic_separable
#print axioms GL3LLC.BoundaryOcticLines.quartic_iff
assert_no_sorry GL3LLC.BoundaryOcticLines.quartic_iff
#print axioms GL3LLC.BoundaryOcticLines.mem_quartic_iff
assert_no_sorry GL3LLC.BoundaryOcticLines.mem_quartic_iff
#print axioms GL3LLC.BoundaryOcticLines.quartic_image
assert_no_sorry GL3LLC.BoundaryOcticLines.quartic_image
#print axioms GL3LLC.BoundaryOcticLines.quartic_splits
assert_no_sorry GL3LLC.BoundaryOcticLines.quartic_splits
#print axioms GL3LLC.BoundaryOcticLines.quartic_card
assert_no_sorry GL3LLC.BoundaryOcticLines.quartic_card
#print axioms GL3LLC.BoundaryOcticPlane.root_card
assert_no_sorry GL3LLC.BoundaryOcticPlane.root_card
#print axioms GL3LLC.BoundaryOcticPlane.four_dvd
assert_no_sorry GL3LLC.BoundaryOcticPlane.four_dvd
#print axioms GL3LLC.BoundaryOcticPlane.scaledS_mem
assert_no_sorry GL3LLC.BoundaryOcticPlane.scaledS_mem
#print axioms GL3LLC.BoundaryOcticPlane.scaledB_order
assert_no_sorry GL3LLC.BoundaryOcticPlane.scaledB_order
#print axioms GL3LLC.BoundaryOcticPlane.scaledB_ne_zero
assert_no_sorry GL3LLC.BoundaryOcticPlane.scaledB_ne_zero
#print axioms GL3LLC.BoundaryOcticPlane.digit_equation
assert_no_sorry GL3LLC.BoundaryOcticPlane.digit_equation
#print axioms GL3LLC.BoundaryOcticPlane.digit_injective
assert_no_sorry GL3LLC.BoundaryOcticPlane.digit_injective
#print axioms GL3LLC.BoundaryOcticPlane.digitEquiv_apply
assert_no_sorry GL3LLC.BoundaryOcticPlane.digitEquiv_apply
#print axioms GL3LLC.BoundaryOcticPlane.splits
assert_no_sorry GL3LLC.BoundaryOcticPlane.splits
#print axioms GL3LLC.BoundaryOcticPlane.finrank
assert_no_sorry GL3LLC.BoundaryOcticPlane.finrank
#print axioms GL3LLC.BoundaryOcticPlane.digit_galois
assert_no_sorry GL3LLC.BoundaryOcticPlane.digit_galois
#print axioms GL3LLC.BoundaryOcticPlane.faithful
assert_no_sorry GL3LLC.BoundaryOcticPlane.faithful
#print axioms GL3LLC.BoundaryOcticPlane.digit_mem
assert_no_sorry GL3LLC.BoundaryOcticPlane.digit_mem
#print axioms GL3LLC.BoundaryOcticPlane.zero_or_digit
assert_no_sorry GL3LLC.BoundaryOcticPlane.zero_or_digit
#print axioms GL3LLC.BoundaryOcticPlane.planeAction_apply
assert_no_sorry GL3LLC.BoundaryOcticPlane.planeAction_apply
#print axioms GL3LLC.BoundaryOcticPlane.planeAction_injective
assert_no_sorry GL3LLC.BoundaryOcticPlane.planeAction_injective
#print axioms GL3LLC.BoundaryOcticPlane.projective
assert_no_sorry GL3LLC.BoundaryOcticPlane.projective
#print axioms GL3LLC.BoundaryOcticPlane.exists_projective
assert_no_sorry GL3LLC.BoundaryOcticPlane.exists_projective
#print axioms GL3LLC.BoundaryTameDescent.boundaryRootPairing_add_left
assert_no_sorry GL3LLC.BoundaryTameDescent.boundaryRootPairing_add_left
#print axioms GL3LLC.BoundaryTameDescent.boundaryRootPairing_add_right
assert_no_sorry GL3LLC.BoundaryTameDescent.boundaryRootPairing_add_right
#print axioms GL3LLC.BoundaryTameDescent.boundaryRootPairing_cube_eq_self
assert_no_sorry GL3LLC.BoundaryTameDescent.boundaryRootPairing_cube_eq_self
#print axioms GL3LLC.BoundaryTameDescent.boundaryRootPairing_zero_iff_same_line
assert_no_sorry GL3LLC.BoundaryTameDescent.boundaryRootPairing_zero_iff_same_line
#print axioms GL3LLC.BoundaryTameDescent.boundaryRootPairing_nondegenerate
assert_no_sorry GL3LLC.BoundaryTameDescent.boundaryRootPairing_nondegenerate
#print axioms GL3LLC.BoundaryOcticPairing.pairing_basis_ne_zero
assert_no_sorry GL3LLC.BoundaryOcticPairing.pairing_basis_ne_zero
#print axioms GL3LLC.BoundaryOcticPairing.det_of_pairing
assert_no_sorry GL3LLC.BoundaryOcticPairing.det_of_pairing
#print axioms GL3LLC.BoundaryOcticPairing.scale_fourth
assert_no_sorry GL3LLC.BoundaryOcticPairing.scale_fourth
#print axioms GL3LLC.BoundaryOcticPairing.pairing_invariant
assert_no_sorry GL3LLC.BoundaryOcticPairing.pairing_invariant
#print axioms GL3LLC.BoundaryOcticPairing.planeAction_det
assert_no_sorry GL3LLC.BoundaryOcticPairing.planeAction_det
#print axioms GL3LLC.BoundaryCompositum.tensor_isField
assert_no_sorry GL3LLC.BoundaryCompositum.tensor_isField
#print axioms GL3LLC.BoundaryCompositum.exists_local_structure
assert_no_sorry GL3LLC.BoundaryCompositum.exists_local_structure
#print axioms GL3LLC.BoundaryCompositum.valuative_of_tower
assert_no_sorry GL3LLC.BoundaryCompositum.valuative_of_tower
#print axioms GL3LLC.BoundaryCompositum.exists_compositum
assert_no_sorry GL3LLC.BoundaryCompositum.exists_compositum
#print axioms GL3LLC.BoundaryCompositum.exists_tensor_equiv
assert_no_sorry GL3LLC.BoundaryCompositum.exists_tensor_equiv
#print axioms GL3LLC.BoundaryCompositum.norm_baseChange
assert_no_sorry GL3LLC.BoundaryCompositum.norm_baseChange
#print axioms GL3LLC.BoundaryCompositum.trace_baseChange
assert_no_sorry GL3LLC.BoundaryCompositum.trace_baseChange
#print axioms GL3LLC.BoundaryCompositum.norm_commute
assert_no_sorry GL3LLC.BoundaryCompositum.norm_commute
#print axioms GL3LLC.BoundaryCompositum.trace_commute
assert_no_sorry GL3LLC.BoundaryCompositum.trace_commute
#print axioms GL3LLC.BoundaryCompositum.norm_scalar_mul
assert_no_sorry GL3LLC.BoundaryCompositum.norm_scalar_mul
#print axioms GL3LLC.BoundaryCompositum.trace_rescaled
assert_no_sorry GL3LLC.BoundaryCompositum.trace_rescaled
#print axioms GL3LLC.BoundaryCompositum.norm_from_T
assert_no_sorry GL3LLC.BoundaryCompositum.norm_from_T
#print axioms GL3LLC.BoundaryCompositum.norm_from_E
assert_no_sorry GL3LLC.BoundaryCompositum.norm_from_E
#print axioms GL3LLC.BoundaryCompositum.trace_from_T
assert_no_sorry GL3LLC.BoundaryCompositum.trace_from_T
#print axioms GL3LLC.BoundaryCompositum.trace_from_E
assert_no_sorry GL3LLC.BoundaryCompositum.trace_from_E
#print axioms GL3LLC.BoundaryFieldPullback.norm_half_bounds
assert_no_sorry GL3LLC.BoundaryFieldPullback.norm_half_bounds
#print axioms GL3LLC.BoundaryFieldPullback.norm_mem
assert_no_sorry GL3LLC.BoundaryFieldPullback.norm_mem
#print axioms GL3LLC.BoundaryFieldPullback.triviality
assert_no_sorry GL3LLC.BoundaryFieldPullback.triviality
#print axioms GL3LLC.BoundaryFieldPullback.linearization
assert_no_sorry GL3LLC.BoundaryFieldPullback.linearization
#print axioms GL3LLC.BoundaryFieldPullback.linearization_trace
assert_no_sorry GL3LLC.BoundaryFieldPullback.linearization_trace
#print axioms GL3LLC.BoundaryFieldPullback.wild_conductor
assert_no_sorry GL3LLC.BoundaryFieldPullback.wild_conductor
#print axioms GL3LLC.BoundaryFieldPullback.swan
assert_no_sorry GL3LLC.BoundaryFieldPullback.swan
#print axioms GL3LLC.TorusProduct.common_eigenvector
assert_no_sorry GL3LLC.TorusProduct.common_eigenvector
#print axioms GL3LLC.AutomorphicCubic.adapted_of_phase
assert_no_sorry GL3LLC.AutomorphicCubic.adapted_of_phase
#print axioms GL3LLC.AutomorphicCubic.scaled_order
assert_no_sorry GL3LLC.AutomorphicCubic.scaled_order
#print axioms GL3LLC.AutomorphicCubic.rescale_adapted
assert_no_sorry GL3LLC.AutomorphicCubic.rescale_adapted
#print axioms GL3LLC.BoundaryTraceResidue.exists_trace
assert_no_sorry GL3LLC.BoundaryTraceResidue.exists_trace
#print axioms GL3LLC.BoundaryTraceResidue.residue_card
assert_no_sorry GL3LLC.BoundaryTraceResidue.residue_card
#print axioms GL3LLC.BoundaryTraceResidue.residue_trace
assert_no_sorry GL3LLC.BoundaryTraceResidue.residue_trace
#print axioms GL3LLC.BoundaryTraceResidue.absolute_residue_trace
assert_no_sorry GL3LLC.BoundaryTraceResidue.absolute_residue_trace
#print axioms GL3LLC.BoundaryTraceResidue.trace_character
assert_no_sorry GL3LLC.BoundaryTraceResidue.trace_character
#print axioms GL3LLC.BoundaryTraceNormalization.divideByUnit_apply
assert_no_sorry GL3LLC.BoundaryTraceNormalization.divideByUnit_apply
#print axioms GL3LLC.BoundaryTraceNormalization.index_prime
assert_no_sorry GL3LLC.BoundaryTraceNormalization.index_prime
#print axioms GL3LLC.BoundaryTraceNormalization.ord_index
assert_no_sorry GL3LLC.BoundaryTraceNormalization.ord_index
#print axioms GL3LLC.BoundaryTraceNormalization.ord_index_top
assert_no_sorry GL3LLC.BoundaryTraceNormalization.ord_index_top
#print axioms GL3LLC.BoundaryTraceNormalization.index_square
assert_no_sorry GL3LLC.BoundaryTraceNormalization.index_square
#print axioms GL3LLC.BoundaryTraceNormalization.exists_normalized
assert_no_sorry GL3LLC.BoundaryTraceNormalization.exists_normalized
#print axioms GL3LLC.BoundaryPrimedQuartic.unit_order
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.unit_order
#print axioms GL3LLC.BoundaryPrimedQuartic.N_order
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.N_order
#print axioms GL3LLC.BoundaryPrimedQuartic.s_order
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.s_order
#print axioms GL3LLC.BoundaryPrimedQuartic.scale_order
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.scale_order
#print axioms GL3LLC.BoundaryPrimedQuartic.leading_B
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.leading_B
#print axioms GL3LLC.BoundaryPrimedQuartic.primed_ratio
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.primed_ratio
#print axioms GL3LLC.BoundaryPrimedQuartic.leading_s
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.leading_s
#print axioms GL3LLC.BoundaryPrimedQuartic.leading_B_sq
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.leading_B_sq
#print axioms GL3LLC.BoundaryPrimedQuartic.primed_splits
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.primed_splits
#print axioms GL3LLC.BoundaryPrimedQuartic.primed_correspondence
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.primed_correspondence
#print axioms GL3LLC.BoundaryPrimedQuartic.primed_root_square
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.primed_root_square
#print axioms GL3LLC.BoundaryPrimedQuartic.exists_primed_root
assert_no_sorry GL3LLC.BoundaryPrimedQuartic.exists_primed_root
#print axioms GL3LLC.CubicParameter.galois_of_quadratic_discriminant
assert_no_sorry GL3LLC.CubicParameter.galois_of_quadratic_discriminant
#print axioms GL3LLC.CubicParameter.boundary_galois
assert_no_sorry GL3LLC.CubicParameter.boundary_galois
#print axioms GL3LLC.CubicParameter.pullback_order
assert_no_sorry GL3LLC.CubicParameter.pullback_order
#print axioms GL3LLC.CubicParameter.pullback_prime
assert_no_sorry GL3LLC.CubicParameter.pullback_prime
#print axioms GL3LLC.CubicParameter.pullback_phase
assert_no_sorry GL3LLC.CubicParameter.pullback_phase
#print axioms GL3LLC.CubicParameter.pullback_swan
assert_no_sorry GL3LLC.CubicParameter.pullback_swan
#print axioms GL3LLC.CubicParameter.pullback_center
assert_no_sorry GL3LLC.CubicParameter.pullback_center
#print axioms GL3LLC.CubicParameter.pullback_generator
assert_no_sorry GL3LLC.CubicParameter.pullback_generator
#print axioms GL3LLC.CubicParameter.pullback_depressed
assert_no_sorry GL3LLC.CubicParameter.pullback_depressed
#print axioms GL3LLC.BoundaryCompositum.exists_lift
assert_no_sorry GL3LLC.BoundaryCompositum.exists_lift
#print axioms GL3LLC.BoundaryCompositum.exists_lift_of_cubic
assert_no_sorry GL3LLC.BoundaryCompositum.exists_lift_of_cubic
#print axioms GL3LLC.BoundaryCompositum.normUnits_invariant
assert_no_sorry GL3LLC.BoundaryCompositum.normUnits_invariant
#print axioms GL3LLC.BoundaryCompositum.compNorm_invariant
assert_no_sorry GL3LLC.BoundaryCompositum.compNorm_invariant
#print axioms GL3LLC.BoundaryCompositum.trace_pullback_invariant
assert_no_sorry GL3LLC.BoundaryCompositum.trace_pullback_invariant
#print axioms GL3LLC.BoundaryCompositum.normalized_trace_invariant
assert_no_sorry GL3LLC.BoundaryCompositum.normalized_trace_invariant
#print axioms GL3LLC.BoundaryTwistDigits.digit_eq
assert_no_sorry GL3LLC.BoundaryTwistDigits.digit_eq
#print axioms GL3LLC.BoundaryTwistDigits.exists_digit_equiv
assert_no_sorry GL3LLC.BoundaryTwistDigits.exists_digit_equiv
#print axioms GL3LLC.BoundaryPairingTransport.determinant_formula
assert_no_sorry GL3LLC.BoundaryPairingTransport.determinant_formula
#print axioms GL3LLC.BoundaryPairingTransport.invariant
assert_no_sorry GL3LLC.BoundaryPairingTransport.invariant
#print axioms GL3LLC.BoundaryCharacterAction.unit_mem_iff
assert_no_sorry GL3LLC.BoundaryCharacterAction.unit_mem_iff
#print axioms GL3LLC.BoundaryCharacterAction.pull_apply
assert_no_sorry GL3LLC.BoundaryCharacterAction.pull_apply
#print axioms GL3LLC.BoundaryCharacterAction.pull_symm
assert_no_sorry GL3LLC.BoundaryCharacterAction.pull_symm
#print axioms GL3LLC.BoundaryCharacterAction.pull_one
assert_no_sorry GL3LLC.BoundaryCharacterAction.pull_one
#print axioms GL3LLC.BoundaryCharacterAction.pull_mul
assert_no_sorry GL3LLC.BoundaryCharacterAction.pull_mul
#print axioms GL3LLC.BoundaryCharacterAction.pull_conductor
assert_no_sorry GL3LLC.BoundaryCharacterAction.pull_conductor
#print axioms GL3LLC.BoundaryCharacterAction.data_character
assert_no_sorry GL3LLC.BoundaryCharacterAction.data_character
#print axioms GL3LLC.BoundaryCharacterAction.data_conductor
assert_no_sorry GL3LLC.BoundaryCharacterAction.data_conductor
#print axioms GL3LLC.BoundaryCharacterAction.pull_linear
assert_no_sorry GL3LLC.BoundaryCharacterAction.pull_linear
#print axioms GL3LLC.BoundaryCharacterAction.twistCoefficient
assert_no_sorry GL3LLC.BoundaryCharacterAction.twistCoefficient
#print axioms GL3LLC.BoundaryCharacterAction.digit_equivariant
assert_no_sorry GL3LLC.BoundaryCharacterAction.digit_equivariant
#print axioms GL3LLC.BoundaryTameBase.upper_bound
assert_no_sorry GL3LLC.BoundaryTameBase.upper_bound
#print axioms GL3LLC.GodementJacquet.twist_twist
assert_no_sorry GL3LLC.GodementJacquet.twist_twist
#print axioms GL3LLC.GodementJacquet.twist_cube_center
assert_no_sorry GL3LLC.GodementJacquet.twist_cube_center
#print axioms GL3LLC.SelfTwist.exists_projective_twist
assert_no_sorry GL3LLC.SelfTwist.exists_projective_twist
#print axioms GL3LLC.MonomialInduction.twistCongr
assert_no_sorry GL3LLC.MonomialInduction.twistCongr
#print axioms GL3LLC.LocalWeil.smoothChar_selfTwist
assert_no_sorry GL3LLC.LocalWeil.smoothChar_selfTwist
#print axioms GL3LLC.AutomorphicCubic.scaled_models
assert_no_sorry GL3LLC.AutomorphicCubic.scaled_models
#print axioms GL3LLC.CubicParameter.boundary_norm_pullback
assert_no_sorry GL3LLC.CubicParameter.boundary_norm_pullback
#print axioms GL3LLC.LocalWeil.mem_selfTwists
assert_no_sorry GL3LLC.LocalWeil.mem_selfTwists
#print axioms GL3LLC.LocalWeil.selfTwistsEquivOfPos
assert_no_sorry GL3LLC.LocalWeil.selfTwistsEquivOfPos
#print axioms GL3LLC.LocalWeil.selfTwistsEquiv
assert_no_sorry GL3LLC.LocalWeil.selfTwistsEquiv
#print axioms GL3LLC.LocalWeil.selfTwistsEquiv_apply
assert_no_sorry GL3LLC.LocalWeil.selfTwistsEquiv_apply
#print axioms GL3LLC.LocalWeil.card_selfTwists
assert_no_sorry GL3LLC.LocalWeil.card_selfTwists
#print axioms GL3LLC.LocalWeil.selfTwist_cube
assert_no_sorry GL3LLC.LocalWeil.selfTwist_cube
#print axioms GL3LLC.LocalWeil.selfTwist_iso
assert_no_sorry GL3LLC.LocalWeil.selfTwist_iso
#print axioms GL3LLC.LocalWeil.epsilon_selfTwist
assert_no_sorry GL3LLC.LocalWeil.epsilon_selfTwist
#print axioms GL3LLC.LocalWeil.smooth_conjugate
assert_no_sorry GL3LLC.LocalWeil.smooth_conjugate
#print axioms GL3LLC.LocalWeil.vectorInduced_conjugate
assert_no_sorry GL3LLC.LocalWeil.vectorInduced_conjugate
#print axioms GL3LLC.LocalWeil.induced_conjugate
assert_no_sorry GL3LLC.LocalWeil.induced_conjugate
#print axioms GL3LLC.LocalWeil.lineEpsilon_conjugate
assert_no_sorry GL3LLC.LocalWeil.lineEpsilon_conjugate
#print axioms GL3LLC.LocalWeil.projective_lift
assert_no_sorry GL3LLC.LocalWeil.projective_lift
#print axioms GL3LLC.LocalWeil.invariant_of_conjugation
assert_no_sorry GL3LLC.LocalWeil.invariant_of_conjugation
#print axioms GL3LLC.LocalWeil.epsilon_conjugate
assert_no_sorry GL3LLC.LocalWeil.epsilon_conjugate
#print axioms GL3LLC.CubicComparison.epsilon_all
assert_no_sorry GL3LLC.CubicComparison.epsilon_all
#print axioms GL3LLC.GodementJacquet.converse_twist
assert_no_sorry GL3LLC.GodementJacquet.converse_twist
#print axioms GL3LLC.CubicComparison.selfTwists_le
assert_no_sorry GL3LLC.CubicComparison.selfTwists_le
#print axioms GL3LLC.CubicComparison.selfTwists_eq
assert_no_sorry GL3LLC.CubicComparison.selfTwists_eq
#print axioms GL3LLC.CubicComparison.projective_rigidity
assert_no_sorry GL3LLC.CubicComparison.projective_rigidity
#print axioms GL3LLC.CubicParameter.cyclic_match
assert_no_sorry GL3LLC.CubicParameter.cyclic_match
#print axioms GL3LLC.CubicParameter.matched_twist_digits
assert_no_sorry GL3LLC.CubicParameter.matched_twist_digits
#print axioms GL3LLC.BoundaryTameBase.cyclic_twists
assert_no_sorry GL3LLC.BoundaryTameBase.cyclic_twists
#print axioms GL3LLC.BoundaryGaloisFactors.normalized_as_trace
assert_no_sorry GL3LLC.BoundaryGaloisFactors.normalized_as_trace
#print axioms GL3LLC.CubicParameter.shifted_pullback
assert_no_sorry GL3LLC.CubicParameter.shifted_pullback
#print axioms GL3LLC.BoundaryAutomorphicInvariant.norm_shift
assert_no_sorry GL3LLC.BoundaryAutomorphicInvariant.norm_shift
#print axioms GL3LLC.SelfTwist.invariant_line_of_permuted
assert_no_sorry GL3LLC.SelfTwist.invariant_line_of_permuted
#print axioms GL3LLC.BoundaryNoStableLine.fixed_imp_one
assert_no_sorry GL3LLC.BoundaryNoStableLine.fixed_imp_one
#print axioms GL3LLC.BoundaryNoStableLine.orbit_injective
assert_no_sorry GL3LLC.BoundaryNoStableLine.orbit_injective
#print axioms GL3LLC.BoundaryNoStableLine.no_stable_line
assert_no_sorry GL3LLC.BoundaryNoStableLine.no_stable_line
#print axioms GL3LLC.BoundaryNoStableLine.plane_no_stable_line
assert_no_sorry GL3LLC.BoundaryNoStableLine.plane_no_stable_line
#print axioms GL3LLC.BoundaryAutomorphicInvariant.epsilon_data
assert_no_sorry GL3LLC.BoundaryAutomorphicInvariant.epsilon_data
#print axioms GL3LLC.BoundaryAutomorphicInvariant.epsilon_pull
assert_no_sorry GL3LLC.BoundaryAutomorphicInvariant.epsilon_pull
#print axioms GL3LLC.CubicParameter.boundary_high_automorphic
assert_no_sorry GL3LLC.CubicParameter.boundary_high_automorphic
#print axioms GL3LLC.BoundaryGaloisFactors.det_conjugate
assert_no_sorry GL3LLC.BoundaryGaloisFactors.det_conjugate
#print axioms GL3LLC.BoundaryProjectiveTwist.relabel_pull
assert_no_sorry GL3LLC.BoundaryProjectiveTwist.relabel_pull
#print axioms GL3LLC.BoundaryProjectiveTwist.pairing_invariant
assert_no_sorry GL3LLC.BoundaryProjectiveTwist.pairing_invariant
#print axioms GL3LLC.BoundaryGaloisFactors.lift_pull
assert_no_sorry GL3LLC.BoundaryGaloisFactors.lift_pull
#print axioms GL3LLC.BoundaryGaloisFactors.line_pull
assert_no_sorry GL3LLC.BoundaryGaloisFactors.line_pull
#print axioms GL3LLC.BoundaryProjectiveTwist.relabel_conjugation
assert_no_sorry GL3LLC.BoundaryProjectiveTwist.relabel_conjugation
#print axioms GL3LLC.BoundaryProjectiveTwist.exists_twist
assert_no_sorry GL3LLC.BoundaryProjectiveTwist.exists_twist
#print axioms GL3LLC.BoundaryPrimitive.primitive
assert_no_sorry GL3LLC.BoundaryPrimitive.primitive
#print axioms GL3LLC.BoundaryGaloisFactors.epsilon_pull
assert_no_sorry GL3LLC.BoundaryGaloisFactors.epsilon_pull
#print axioms GL3LLC.BoundaryGaloisFactors.weil_pull
assert_no_sorry GL3LLC.BoundaryGaloisFactors.weil_pull
#print axioms GL3LLC.BoundaryGaloisFactors.stable_selfTwists
assert_no_sorry GL3LLC.BoundaryGaloisFactors.stable_selfTwists
#print axioms GL3LLC.BoundaryGaloisFactors.conjugate_factors
assert_no_sorry GL3LLC.BoundaryGaloisFactors.conjugate_factors
#print axioms GL3LLC.CubicParameter.high_of_matches
assert_no_sorry GL3LLC.CubicParameter.high_of_matches
#print axioms GL3LLC.BoundaryTameBase.automorphic_invariant
assert_no_sorry GL3LLC.BoundaryTameBase.automorphic_invariant
#print axioms GL3LLC.BoundaryTameBase.linear_invariance
assert_no_sorry GL3LLC.BoundaryTameBase.linear_invariance
#print axioms GL3LLC.LocalWeil.inertia_of_wild_restriction
assert_no_sorry GL3LLC.LocalWeil.inertia_of_wild_restriction
#print axioms GL3LLC.LocalWeil.tame_extension
assert_no_sorry GL3LLC.LocalWeil.tame_extension
#print axioms GL3LLC.LocalWeil.swan_tame_restriction
assert_no_sorry GL3LLC.LocalWeil.swan_tame_restriction
#print axioms GL3LLC.LocalWeil.tame_extension_swan
assert_no_sorry GL3LLC.LocalWeil.tame_extension_swan
#print axioms GL3LLC.CubicParameter.boundary_extension
assert_no_sorry GL3LLC.CubicParameter.boundary_extension
#print axioms GL3LLC.CubicParameter.boundary_high_match
assert_no_sorry GL3LLC.CubicParameter.boundary_high_match
#print axioms GL3LLC.CubicParameter.tame_high_descent
assert_no_sorry GL3LLC.CubicParameter.tame_high_descent
#print axioms GL3LLC.CubicParameter.mixed_high_matching
assert_no_sorry GL3LLC.CubicParameter.mixed_high_matching
#print axioms GL3LLC.CubicSourceUnits.cube_div_norm_mem
assert_no_sorry GL3LLC.CubicSourceUnits.cube_div_norm_mem
#print axioms GL3LLC.CubicSourceUnits.principal_pow
assert_no_sorry GL3LLC.CubicSourceUnits.principal_pow
#print axioms GL3LLC.CubicSourceUnits.quasiChar_pow
assert_no_sorry GL3LLC.CubicSourceUnits.quasiChar_pow
#print axioms GL3LLC.CubicSourceUnits.addChar_pow
assert_no_sorry GL3LLC.CubicSourceUnits.addChar_pow
#print axioms GL3LLC.CubicSourceGaussian.norm_order
assert_no_sorry GL3LLC.CubicSourceGaussian.norm_order
#print axioms GL3LLC.CubicSourceGaussian.factor_fourth
assert_no_sorry GL3LLC.CubicSourceGaussian.factor_fourth
#print axioms GL3LLC.CubicSourceGaussian.stationary_norm
assert_no_sorry GL3LLC.CubicSourceGaussian.stationary_norm
#print axioms GL3LLC.NormPullbackConstants.norm_trace_baseChange
assert_no_sorry GL3LLC.NormPullbackConstants.norm_trace_baseChange
#print axioms GL3LLC.NormPullbackConstants.norm_trace_coprime
assert_no_sorry GL3LLC.NormPullbackConstants.norm_trace_coprime
#print axioms GL3LLC.NormPullbackConstants.norm_trace_power
assert_no_sorry GL3LLC.NormPullbackConstants.norm_trace_power
#print axioms GL3LLC.NormPullbackConstants.character_power
assert_no_sorry GL3LLC.NormPullbackConstants.character_power
#print axioms GL3LLC.NormPullbackConstants.conceptual
assert_no_sorry GL3LLC.NormPullbackConstants.conceptual
#print axioms GL3LLC.NormPullbackConstants.ratio_fourth
assert_no_sorry GL3LLC.NormPullbackConstants.ratio_fourth
#print axioms GL3LLC.NormPullbackConstants.cancel_fourth
assert_no_sorry GL3LLC.NormPullbackConstants.cancel_fourth
#print axioms GL3LLC.TameQuadraticPullback.second_coefficient
assert_no_sorry GL3LLC.TameQuadraticPullback.second_coefficient
#print axioms GL3LLC.TameQuadraticPullback.third_bounds
assert_no_sorry GL3LLC.TameQuadraticPullback.third_bounds
#print axioms GL3LLC.TameQuadraticPullback.log_norm
assert_no_sorry GL3LLC.TameQuadraticPullback.log_norm
#print axioms GL3LLC.TameQuadraticPullback.quadratic
assert_no_sorry GL3LLC.TameQuadraticPullback.quadratic
#print axioms GL3LLC.TameQuadraticPullback.linearizes
assert_no_sorry GL3LLC.TameQuadraticPullback.linearizes
#print axioms GL3LLC.CubicWeil.exists_linearizer
assert_no_sorry GL3LLC.CubicWeil.exists_linearizer
#print axioms GL3LLC.CubicWeil.linearizes_mul_tame
assert_no_sorry GL3LLC.CubicWeil.linearizes_mul_tame
#print axioms GL3LLC.CubicParameter.exists_shift_of_linearizes
assert_no_sorry GL3LLC.CubicParameter.exists_shift_of_linearizes
#print axioms GL3LLC.CubicParameter.exists_linearized_shift
assert_no_sorry GL3LLC.CubicParameter.exists_linearized_shift
#print axioms GL3LLC.CubicParameter.rescaled_model
assert_no_sorry GL3LLC.CubicParameter.rescaled_model
#print axioms GL3LLC.CubicParameter.rescaled_linearizes
assert_no_sorry GL3LLC.CubicParameter.rescaled_linearizes
#print axioms GL3LLC.CubicParameter.rescaled_factor
assert_no_sorry GL3LLC.CubicParameter.rescaled_factor
#print axioms GL3LLC.CyclicEpsilonScale.scaled_data
assert_no_sorry GL3LLC.CyclicEpsilonScale.scaled_data
#print axioms GL3LLC.CyclicEpsilonScale.line_scale
assert_no_sorry GL3LLC.CyclicEpsilonScale.line_scale
#print axioms GL3LLC.CubicScalarTwist.stationaryGaussian_fourth
assert_no_sorry GL3LLC.CubicScalarTwist.stationaryGaussian_fourth
#print axioms GL3LLC.LocalWeil.lineEpsilon_fourth
assert_no_sorry GL3LLC.LocalWeil.lineEpsilon_fourth
#print axioms GL3LLC.LocalWeil.principal_of_map
assert_no_sorry GL3LLC.LocalWeil.principal_of_map
#print axioms GL3LLC.ThreePrimary.mul
assert_no_sorry GL3LLC.ThreePrimary.mul
#print axioms GL3LLC.ThreePrimary.div
assert_no_sorry GL3LLC.ThreePrimary.div
#print axioms GL3LLC.ThreePrimary.of_cube
assert_no_sorry GL3LLC.ThreePrimary.of_cube
#print axioms GL3LLC.ThreePrimary.descend
assert_no_sorry GL3LLC.ThreePrimary.descend
#print axioms GL3LLC.NormPullbackConstants.epsilon_half
assert_no_sorry GL3LLC.NormPullbackConstants.epsilon_half
#print axioms GL3LLC.CubicParameter.conceptual_factor_at
assert_no_sorry GL3LLC.CubicParameter.conceptual_factor_at
#print axioms GL3LLC.CubicParameter.conceptual_factor
assert_no_sorry GL3LLC.CubicParameter.conceptual_factor
#print axioms GL3LLC.CubicParameter.rescaled_epsilon
assert_no_sorry GL3LLC.CubicParameter.rescaled_epsilon
#print axioms GL3LLC.CubicParameter.tame_twist_factor
assert_no_sorry GL3LLC.CubicParameter.tame_twist_factor
#print axioms GL3LLC.CyclicEpsilonScale.lambda_scale
assert_no_sorry GL3LLC.CyclicEpsilonScale.lambda_scale
#print axioms GL3LLC.CyclicEpsilonScale.induced_scale
assert_no_sorry GL3LLC.CyclicEpsilonScale.induced_scale
#print axioms GL3LLC.CyclicEpsilonScale.twist_scale
assert_no_sorry GL3LLC.CyclicEpsilonScale.twist_scale
#print axioms GL3LLC.CubicParameter.scale_match
assert_no_sorry GL3LLC.CubicParameter.scale_match
#print axioms GL3LLC.CubicParameter.match_class
assert_no_sorry GL3LLC.CubicParameter.match_class
#print axioms GL3LLC.CubicInductionConstant.langlandsConstant_fourth
assert_no_sorry GL3LLC.CubicInductionConstant.langlandsConstant_fourth
#print axioms GL3LLC.LocalWeil.restriction_fourth
assert_no_sorry GL3LLC.LocalWeil.restriction_fourth
#print axioms GL3LLC.LocalWeil.descend_class
assert_no_sorry GL3LLC.LocalWeil.descend_class
#print axioms GL3LLC.CubicParameter.primary_ratio
assert_no_sorry GL3LLC.CubicParameter.primary_ratio
#print axioms GL3LLC.CubicParameter.descend_twist
assert_no_sorry GL3LLC.CubicParameter.descend_twist
#print axioms GL3LLC.CubicParameter.norm_descent
assert_no_sorry GL3LLC.CubicParameter.norm_descent
#print axioms GL3LLC.CubicParameter.tame_descent
assert_no_sorry GL3LLC.CubicParameter.tame_descent
#print axioms GL3LLC.CubicParameter.mixed_matching
assert_no_sorry GL3LLC.CubicParameter.mixed_matching
#print axioms GL3LLC.CubicParameter.mixed_all_minimal
assert_no_sorry GL3LLC.CubicParameter.mixed_all_minimal
#print axioms GL3LLC.CyclicLoweringLayer.norm_layer
assert_no_sorry GL3LLC.CyclicLoweringLayer.norm_layer
#print axioms GL3LLC.CyclicLoweringLayer.cancel
assert_no_sorry GL3LLC.CyclicLoweringLayer.cancel
#print axioms GL3LLC.CyclicLoweringLayer.unique
assert_no_sorry GL3LLC.CyclicLoweringLayer.unique
#print axioms GL3LLC.CyclicLoweringLayer.transfer
assert_no_sorry GL3LLC.CyclicLoweringLayer.transfer
#print axioms GL3LLC.TameLoweringLayer.scalar_mem
assert_no_sorry GL3LLC.TameLoweringLayer.scalar_mem
#print axioms GL3LLC.TameLoweringLayer.norm_product
assert_no_sorry GL3LLC.TameLoweringLayer.norm_product
#print axioms GL3LLC.TameLoweringLayer.norm_mem
assert_no_sorry GL3LLC.TameLoweringLayer.norm_mem
#print axioms GL3LLC.TameLoweringLayer.descend
assert_no_sorry GL3LLC.TameLoweringLayer.descend
#print axioms GL3LLC.SelfTwist.of_projective_center
assert_no_sorry GL3LLC.SelfTwist.of_projective_center
#print axioms GL3LLC.SelfTwist.exists_of_pgroup
assert_no_sorry GL3LLC.SelfTwist.exists_of_pgroup
#print axioms GL3LLC.SelfTwist.scalar_of_conjugation
assert_no_sorry GL3LLC.SelfTwist.scalar_of_conjugation
#print axioms GL3LLC.SelfTwist.of_stable_line
assert_no_sorry GL3LLC.SelfTwist.of_stable_line
#print axioms GL3LLC.SelfTwist.extend_on_range
assert_no_sorry GL3LLC.SelfTwist.extend_on_range
#print axioms GL3LLC.SelfTwist.extend_subgroup
assert_no_sorry GL3LLC.SelfTwist.extend_subgroup
#print axioms GL3LLC.SelfTwist.extend_fixed
assert_no_sorry GL3LLC.SelfTwist.extend_fixed
#print axioms GL3LLC.SelfTwist.conjugationAction_apply
assert_no_sorry GL3LLC.SelfTwist.conjugationAction_apply
#print axioms GL3LLC.SelfTwist.conjugationAction_eigen
assert_no_sorry GL3LLC.SelfTwist.conjugationAction_eigen
#print axioms GL3LLC.SelfTwist.conjugationAction_trivial
assert_no_sorry GL3LLC.SelfTwist.conjugationAction_trivial
#print axioms GL3LLC.SelfTwist.conjugationAction_inner
assert_no_sorry GL3LLC.SelfTwist.conjugationAction_inner
#print axioms GL3LLC.TameSmallAction.exists_fixed
assert_no_sorry GL3LLC.TameSmallAction.exists_fixed
#print axioms GL3LLC.TameSmallAction.index_two_power
assert_no_sorry GL3LLC.TameSmallAction.index_two_power
#print axioms GL3LLC.MonomialInduction.Frame.induced_of_selfTwist
assert_no_sorry GL3LLC.MonomialInduction.Frame.induced_of_selfTwist
#print axioms GL3LLC.MonomialInduction.Frame.eigenvector_scalar
assert_no_sorry GL3LLC.MonomialInduction.Frame.eigenvector_scalar
#print axioms GL3LLC.MonomialInduction.Frame.stabilizes_of_invariant
assert_no_sorry GL3LLC.MonomialInduction.Frame.stabilizes_of_invariant
#print axioms GL3LLC.MonomialInduction.Frame.exists_translate_coord
assert_no_sorry GL3LLC.MonomialInduction.Frame.exists_translate_coord
#print axioms GL3LLC.LocalWeil.wild_iso
assert_no_sorry GL3LLC.LocalWeil.wild_iso
#print axioms GL3LLC.LocalWeil.cyclic_lower_break
assert_no_sorry GL3LLC.LocalWeil.cyclic_lower_break
#print axioms GL3LLC.LocalWeil.wildMap_injective
assert_no_sorry GL3LLC.LocalWeil.wildMap_injective
#print axioms GL3LLC.LocalWeil.wildMap_normal
assert_no_sorry GL3LLC.LocalWeil.wildMap_normal
#print axioms GL3LLC.LocalWeil.selfTwist_index
assert_no_sorry GL3LLC.LocalWeil.selfTwist_index
#print axioms GL3LLC.LocalWeil.unramified_trace_conductor
assert_no_sorry GL3LLC.LocalWeil.unramified_trace_conductor
#print axioms GL3LLC.LocalWeil.power_residueDegree
assert_no_sorry GL3LLC.LocalWeil.power_residueDegree
#print axioms GL3LLC.LocalWeil.unramifiedTwists_dvd_three
assert_no_sorry GL3LLC.LocalWeil.unramifiedTwists_dvd_three
#print axioms GL3LLC.LocalWeil.unramifiedTwists_three
assert_no_sorry GL3LLC.LocalWeil.unramifiedTwists_three
#print axioms GL3LLC.LocalWeil.unramifiedTwists_iso
assert_no_sorry GL3LLC.LocalWeil.unramifiedTwists_iso
#print axioms GL3LLC.LocalWeil.unramifiedTwists_twist
assert_no_sorry GL3LLC.LocalWeil.unramifiedTwists_twist
#print axioms GL3LLC.LocalWeil.irreducible_iso
assert_no_sorry GL3LLC.LocalWeil.irreducible_iso
#print axioms GL3LLC.LocalWeil.pull_compNorm
assert_no_sorry GL3LLC.LocalWeil.pull_compNorm
#print axioms GL3LLC.LocalWeil.regular_mul_compNorm_iff
assert_no_sorry GL3LLC.LocalWeil.regular_mul_compNorm_iff
#print axioms GL3LLC.LocalWeil.unramified_rectifier
assert_no_sorry GL3LLC.LocalWeil.unramified_rectifier
#print axioms GL3LLC.LocalWeil.regular_conductor_pos
assert_no_sorry GL3LLC.LocalWeil.regular_conductor_pos
#print axioms GL3LLC.LocalWeil.regular_ne_compNorm
assert_no_sorry GL3LLC.LocalWeil.regular_ne_compNorm
#print axioms GL3LLC.RankThree.Auto.cls_eq_iff
assert_no_sorry GL3LLC.RankThree.Auto.cls_eq_iff
#print axioms GL3LLC.RankThree.Auto.cls_surjective
assert_no_sorry GL3LLC.RankThree.Auto.cls_surjective
#print axioms GL3LLC.RankThree.Auto.twists_eq
assert_no_sorry GL3LLC.RankThree.Auto.twists_eq
#print axioms GL3LLC.RankThree.Auto.number_eq
assert_no_sorry GL3LLC.RankThree.Auto.number_eq
#print axioms GL3LLC.RankThree.Auto.number_cls
assert_no_sorry GL3LLC.RankThree.Auto.number_cls
#print axioms GL3LLC.RankThree.Weil.cls_eq_iff
assert_no_sorry GL3LLC.RankThree.Weil.cls_eq_iff
#print axioms GL3LLC.RankThree.Weil.cls_surjective
assert_no_sorry GL3LLC.RankThree.Weil.cls_surjective
#print axioms GL3LLC.RankThree.Weil.number_eq
assert_no_sorry GL3LLC.RankThree.Weil.number_eq
#print axioms GL3LLC.RankThree.Weil.number_cls
assert_no_sorry GL3LLC.RankThree.Weil.number_cls
#print axioms GL3LLC.LocalWeil.recMap_mem_unitGroup_of_mem_inertia
assert_no_sorry GL3LLC.LocalWeil.recMap_mem_unitGroup_of_mem_inertia
#print axioms GL3LLC.LocalWeil.exists_noninvariant_unit_of_wild_induced
assert_no_sorry GL3LLC.LocalWeil.exists_noninvariant_unit_of_wild_induced
#print axioms GL3LLC.LocalWeil.break_lt_swan_of_wild_induced
assert_no_sorry GL3LLC.LocalWeil.break_lt_swan_of_wild_induced
#print axioms GL3LLC.LocalWeil.twist_artin_pull
assert_no_sorry GL3LLC.LocalWeil.twist_artin_pull
#print axioms GL3LLC.LocalWeil.twist_artin_induced
assert_no_sorry GL3LLC.LocalWeil.twist_artin_induced
#print axioms GL3LLC.LocalWeil.induced_of_selfTwist
assert_no_sorry GL3LLC.LocalWeil.induced_of_selfTwist
#print axioms GL3LLC.LocalWeil.inertia_fixes_teichmuller
assert_no_sorry GL3LLC.LocalWeil.inertia_fixes_teichmuller
#print axioms GL3LLC.LocalWeil.projection_mem_lower_zero
assert_no_sorry GL3LLC.LocalWeil.projection_mem_lower_zero
#print axioms GL3LLC.LocalWeil.cubic_ramified_of_inertia
assert_no_sorry GL3LLC.LocalWeil.cubic_ramified_of_inertia
#print axioms GL3LLC.LocalWeil.mem_inertia_iff_recMap_mem_unitGroup
assert_no_sorry GL3LLC.LocalWeil.mem_inertia_iff_recMap_mem_unitGroup
#print axioms GL3LLC.LocalWeil.cubic_unramified_of_inertia
assert_no_sorry GL3LLC.LocalWeil.cubic_unramified_of_inertia
#print axioms GL3LLC.LocalWeil.mem_unramifiedTwists
assert_no_sorry GL3LLC.LocalWeil.mem_unramifiedTwists
#print axioms GL3LLC.LocalWeil.exists_unramified_cube
assert_no_sorry GL3LLC.LocalWeil.exists_unramified_cube
#print axioms GL3LLC.LocalWeil.unramified_cube_inclusion
assert_no_sorry GL3LLC.LocalWeil.unramified_cube_inclusion
#print axioms GL3LLC.LocalWeil.unramifiedTwists_induced
assert_no_sorry GL3LLC.LocalWeil.unramifiedTwists_induced
#print axioms GL3LLC.LocalWeil.permuted_of_induced
assert_no_sorry GL3LLC.LocalWeil.permuted_of_induced
#print axioms GL3LLC.LocalWeil.regular_of_irreducible_induced
assert_no_sorry GL3LLC.LocalWeil.regular_of_irreducible_induced
#print axioms GL3LLC.LocalWeil.irreducible_induced_iff
assert_no_sorry GL3LLC.LocalWeil.irreducible_induced_iff
#print axioms GL3LLC.LocalWeil.induced_iso_iff_of_galois
assert_no_sorry GL3LLC.LocalWeil.induced_iso_iff_of_galois
#print axioms GL3LLC.LocalWeil.induced_iso_iff
assert_no_sorry GL3LLC.LocalWeil.induced_iso_iff
#print axioms GL3LLC.LocalWeil.cyclic_cubic_lambda
assert_no_sorry GL3LLC.LocalWeil.cyclic_cubic_lambda
#print axioms GL3LLC.LocalWeil.unramified_cubic_epsilon
assert_no_sorry GL3LLC.LocalWeil.unramified_cubic_epsilon
#print axioms GL3LLC.LocalWeil.unramified_cubic_swan
assert_no_sorry GL3LLC.LocalWeil.unramified_cubic_swan
#print axioms GL3LLC.LocalWeil.artinConductor_iso
assert_no_sorry GL3LLC.LocalWeil.artinConductor_iso
#print axioms GL3LLC.LocalWeil.swan_iso
assert_no_sorry GL3LLC.LocalWeil.swan_iso
#print axioms GL3LLC.LocalWeil.unramified_orbit
assert_no_sorry GL3LLC.LocalWeil.unramified_orbit
#print axioms GL3LLC.LocalWeil.cyclic_restriction_conductor
assert_no_sorry GL3LLC.LocalWeil.cyclic_restriction_conductor
#print axioms GL3LLC.LocalWeil.cyclic_lower_swan
assert_no_sorry GL3LLC.LocalWeil.cyclic_lower_swan
#print axioms GL3LLC.LocalWeil.cyclic_lowering
assert_no_sorry GL3LLC.LocalWeil.cyclic_lowering
#print axioms GL3LLC.LocalWeil.wild_power_small
assert_no_sorry GL3LLC.LocalWeil.wild_power_small
#print axioms GL3LLC.LocalWeil.mem_wild_of_power_small
assert_no_sorry GL3LLC.LocalWeil.mem_wild_of_power_small
#print axioms GL3LLC.LocalWeil.small_of_inclusion
assert_no_sorry GL3LLC.LocalWeil.small_of_inclusion
#print axioms GL3LLC.LocalWeil.inclusion_mem_wild_iff
assert_no_sorry GL3LLC.LocalWeil.inclusion_mem_wild_iff
#print axioms GL3LLC.LocalWeil.wildMap_le_inclusion
assert_no_sorry GL3LLC.LocalWeil.wildMap_le_inclusion
#print axioms GL3LLC.LocalWeil.wildMap_lift
assert_no_sorry GL3LLC.LocalWeil.wildMap_lift
#print axioms GL3LLC.LocalWeil.wildMap_range_eq
assert_no_sorry GL3LLC.LocalWeil.wildMap_range_eq
#print axioms GL3LLC.LocalWeil.exists_inclusion
assert_no_sorry GL3LLC.LocalWeil.exists_inclusion
#print axioms GL3LLC.LocalWeil.selfTwist_field
assert_no_sorry GL3LLC.LocalWeil.selfTwist_field
#print axioms GL3LLC.LocalWeil.tame_fixed_subgroup
assert_no_sorry GL3LLC.LocalWeil.tame_fixed_subgroup
#print axioms GL3LLC.LocalWeil.tame_fixed_field
assert_no_sorry GL3LLC.LocalWeil.tame_fixed_field
#print axioms GL3LLC.LocalWeil.wild_restrict
assert_no_sorry GL3LLC.LocalWeil.wild_restrict
#print axioms GL3LLC.LocalWeil.wild_twists_card
assert_no_sorry GL3LLC.LocalWeil.wild_twists_card
#print axioms GL3LLC.LocalWeil.tame_selfTwist
assert_no_sorry GL3LLC.LocalWeil.tame_selfTwist
#print axioms GL3LLC.LocalWeil.wild_rank_one
assert_no_sorry GL3LLC.LocalWeil.wild_rank_one
#print axioms GL3LLC.LocalWeil.wild_cyclic_conductor
assert_no_sorry GL3LLC.LocalWeil.wild_cyclic_conductor
#print axioms GL3LLC.LocalWeil.wild_lowering
assert_no_sorry GL3LLC.LocalWeil.wild_lowering
#print axioms GL3LLC.LocalWeil.unramified_induction
assert_no_sorry GL3LLC.LocalWeil.unramified_induction
#print axioms GL3LLC.LocalWeil.inertia_of_not_three
assert_no_sorry GL3LLC.LocalWeil.inertia_of_not_three
#print axioms GL3LLC.LocalWeil.wild_of_not_three
assert_no_sorry GL3LLC.LocalWeil.wild_of_not_three
#print axioms GL3LLC.LocalWeil.weil_conductor_lowering
assert_no_sorry GL3LLC.LocalWeil.weil_conductor_lowering
#print axioms GL3LLC.LocalWeil.primitive_rank_one
assert_no_sorry GL3LLC.LocalWeil.primitive_rank_one
#print axioms GL3LLC.LocalWeil.exists_unramified_cubic
assert_no_sorry GL3LLC.LocalWeil.exists_unramified_cubic
#print axioms GL3LLC.LocalWeil.regular_iff_ne_compNorm
assert_no_sorry GL3LLC.LocalWeil.regular_iff_ne_compNorm
#print axioms GL3LLC.LocalWeil.regular_standardL
assert_no_sorry GL3LLC.LocalWeil.regular_standardL
#print axioms GL3LLC.RankThree.induction_cls_eq_iff
assert_no_sorry GL3LLC.RankThree.induction_cls_eq_iff
#print axioms GL3LLC.RankThree.weilEquiv
assert_no_sorry GL3LLC.RankThree.weilEquiv
#print axioms GL3LLC.RankThree.weilEquiv_orbit
assert_no_sorry GL3LLC.RankThree.weilEquiv_orbit
#print axioms GL3LLC.RankThree.unramified_admissible_iff
assert_no_sorry GL3LLC.RankThree.unramified_admissible_iff
#print axioms GL3LLC.LocalWeil.exists_unramified_value
assert_no_sorry GL3LLC.LocalWeil.exists_unramified_value
#print axioms GL3LLC.LocalWeil.standardL_eq_of_inertia
assert_no_sorry GL3LLC.LocalWeil.standardL_eq_of_inertia
#print axioms GL3LLC.LocalWeil.standardL_eq_one
assert_no_sorry GL3LLC.LocalWeil.standardL_eq_one
#print axioms GL3LLC.LocalWeil.lineL_eq_one
assert_no_sorry GL3LLC.LocalWeil.lineL_eq_one
#print axioms GL3LLC.LocalWeil.lineL_uniformizer
assert_no_sorry GL3LLC.LocalWeil.lineL_uniformizer
#print axioms GL3LLC.LocalWeil.regular_lineL
assert_no_sorry GL3LLC.LocalWeil.regular_lineL
#print axioms GL3LLC.RankThree.orbit_eq_iff
assert_no_sorry GL3LLC.RankThree.orbit_eq_iff
#print axioms GL3LLC.RankThree.orbit_surjective
assert_no_sorry GL3LLC.RankThree.orbit_surjective
#print axioms GL3LLC.RankThree.essentiallyTame_three
assert_no_sorry GL3LLC.RankThree.essentiallyTame_three
#print axioms GL3LLC.RankThree.essentiallyTame_iff
assert_no_sorry GL3LLC.RankThree.essentiallyTame_iff
#print axioms GL3LLC.RankThree.tameAutoEquiv
assert_no_sorry GL3LLC.RankThree.tameAutoEquiv
#print axioms GL3LLC.RankThree.tameWeilEquiv
assert_no_sorry GL3LLC.RankThree.tameWeilEquiv
#print axioms GL3LLC.RankThree.Auto.cls_twist
assert_no_sorry GL3LLC.RankThree.Auto.cls_twist
#print axioms GL3LLC.RankThree.Auto.scalar_iso
assert_no_sorry GL3LLC.RankThree.Auto.scalar_iso
#print axioms GL3LLC.RankThree.Auto.scalar_cls
assert_no_sorry GL3LLC.RankThree.Auto.scalar_cls
#print axioms GL3LLC.RankThree.Weil.standardL_eq_one
assert_no_sorry GL3LLC.RankThree.Weil.standardL_eq_one
#print axioms GL3LLC.RankThree.Weil.standardL_cls
assert_no_sorry GL3LLC.RankThree.Weil.standardL_cls
#print axioms GL3LLC.RankThree.AutoClass.twist_twist
assert_no_sorry GL3LLC.RankThree.AutoClass.twist_twist
#print axioms GL3LLC.RankThree.AutoClass.twist_one
assert_no_sorry GL3LLC.RankThree.AutoClass.twist_one
#print axioms GL3LLC.RankThree.AutoClass.number_twist
assert_no_sorry GL3LLC.RankThree.AutoClass.number_twist
#print axioms GL3LLC.RankThree.AutoClass.twist_cancel
assert_no_sorry GL3LLC.RankThree.AutoClass.twist_cancel
#print axioms GL3LLC.RankThree.AutoClass.twist_cancel_left
assert_no_sorry GL3LLC.RankThree.AutoClass.twist_cancel_left
#print axioms GL3LLC.RankThree.AutoClass.twist_inj
assert_no_sorry GL3LLC.RankThree.AutoClass.twist_inj
#print axioms GL3LLC.RankThree.AutoClass.scalar_twist
assert_no_sorry GL3LLC.RankThree.AutoClass.scalar_twist
#print axioms GL3LLC.RankThree.AutoClass.scalar_unique
assert_no_sorry GL3LLC.RankThree.AutoClass.scalar_unique
#print axioms GL3LLC.RankThree.Pair.intermediate
assert_no_sorry GL3LLC.RankThree.Pair.intermediate
#print axioms GL3LLC.RankThree.Pair.unramified_or_totally_ramified
assert_no_sorry GL3LLC.RankThree.Pair.unramified_or_totally_ramified
#print axioms GL3LLC.RankThree.Pair.cls_eq_iff
assert_no_sorry GL3LLC.RankThree.Pair.cls_eq_iff
#print axioms GL3LLC.RankThree.Pair.cls_surjective
assert_no_sorry GL3LLC.RankThree.Pair.cls_surjective
#print axioms GL3LLC.LocalWeil.artin_unramified_twist
assert_no_sorry GL3LLC.LocalWeil.artin_unramified_twist
#print axioms GL3LLC.LocalWeil.normalizing_twist
assert_no_sorry GL3LLC.LocalWeil.normalizing_twist
#print axioms GL3LLC.RankThree.allWeilEquiv
assert_no_sorry GL3LLC.RankThree.allWeilEquiv
#print axioms GL3LLC.RankThree.Weil.cls_twist
assert_no_sorry GL3LLC.RankThree.Weil.cls_twist
#print axioms GL3LLC.RankThree.Weil.det_spec
assert_no_sorry GL3LLC.RankThree.Weil.det_spec
#print axioms GL3LLC.RankThree.Weil.det_iso
assert_no_sorry GL3LLC.RankThree.Weil.det_iso
#print axioms GL3LLC.RankThree.Weil.det_cls
assert_no_sorry GL3LLC.RankThree.Weil.det_cls
#print axioms GL3LLC.RankThree.Weil.eps_cls
assert_no_sorry GL3LLC.RankThree.Weil.eps_cls
#print axioms GL3LLC.RankThree.Weil.swan_cls
assert_no_sorry GL3LLC.RankThree.Weil.swan_cls
#print axioms GL3LLC.RankThree.Weil.standardL_twist
assert_no_sorry GL3LLC.RankThree.Weil.standardL_twist
#print axioms GL3LLC.RankThree.WeilClass.twist_twist
assert_no_sorry GL3LLC.RankThree.WeilClass.twist_twist
#print axioms GL3LLC.RankThree.WeilClass.twist_one
assert_no_sorry GL3LLC.RankThree.WeilClass.twist_one
#print axioms GL3LLC.RankThree.WeilClass.number_twist
assert_no_sorry GL3LLC.RankThree.WeilClass.number_twist
#print axioms GL3LLC.RankThree.WeilClass.twist_cancel
assert_no_sorry GL3LLC.RankThree.WeilClass.twist_cancel
#print axioms GL3LLC.RankThree.WeilClass.twist_cancel_left
assert_no_sorry GL3LLC.RankThree.WeilClass.twist_cancel_left
#print axioms GL3LLC.RankThree.WeilClass.twist_inj
assert_no_sorry GL3LLC.RankThree.WeilClass.twist_inj
#print axioms GL3LLC.RankThree.WeilClass.det_twist
assert_no_sorry GL3LLC.RankThree.WeilClass.det_twist
#print axioms GL3LLC.RankThree.WeilClass.number_dvd_three
assert_no_sorry GL3LLC.RankThree.WeilClass.number_dvd_three
#print axioms GL3LLC.RankThree.WeilClass.tame
assert_no_sorry GL3LLC.RankThree.WeilClass.tame
#print axioms GL3LLC.RankThree.WeilClass.normalize
assert_no_sorry GL3LLC.RankThree.WeilClass.normalize
#print axioms GL3LLC.RankThree.WeilClass.standardL_twist
assert_no_sorry GL3LLC.RankThree.WeilClass.standardL_twist
#print axioms GL3LLC.RankThree.match_twist_iff
assert_no_sorry GL3LLC.RankThree.match_twist_iff
#print axioms GL3LLC.RankThree.Match.twist
assert_no_sorry GL3LLC.RankThree.Match.twist
#print axioms GL3LLC.RankThree.Match.eps
assert_no_sorry GL3LLC.RankThree.Match.eps
#print axioms GL3LLC.RankThree.Match.swan
assert_no_sorry GL3LLC.RankThree.Match.swan
#print axioms GL3LLC.RankThree.Match.twisted_swan
assert_no_sorry GL3LLC.RankThree.Match.twisted_swan
#print axioms GL3LLC.RankThree.Match.det_eq_one_iff
assert_no_sorry GL3LLC.RankThree.Match.det_eq_one_iff
#print axioms GL3LLC.RankThree.match_cls
assert_no_sorry GL3LLC.RankThree.match_cls
#print axioms GL3LLC.RankThree.mixed_prime
assert_no_sorry GL3LLC.RankThree.mixed_prime
#print axioms GL3LLC.RankThree.mixed_ramified
assert_no_sorry GL3LLC.RankThree.mixed_ramified
#print axioms GL3LLC.RankThree.normalized_correspondence
assert_no_sorry GL3LLC.RankThree.normalized_correspondence
#print axioms GL3LLC.RankThree.prime_correspondence
assert_no_sorry GL3LLC.RankThree.prime_correspondence
#print axioms GL3LLC.RankThree.Match.unique_auto
assert_no_sorry GL3LLC.RankThree.Match.unique_auto
#print axioms GL3LLC.RankThree.allAutoEquiv
assert_no_sorry GL3LLC.RankThree.allAutoEquiv
#print axioms GL3LLC.RankThree.AutoClass.number_dvd_three
assert_no_sorry GL3LLC.RankThree.AutoClass.number_dvd_three
#print axioms GL3LLC.RankThree.AutoClass.tame
assert_no_sorry GL3LLC.RankThree.AutoClass.tame
#print axioms GL3LLC.RankThree.standardL_twist
assert_no_sorry GL3LLC.RankThree.standardL_twist
#print axioms GL3LLC.RankThree.pairTameWeilEquiv
assert_no_sorry GL3LLC.RankThree.pairTameWeilEquiv
#print axioms GL3LLC.RankThree.pairTameWeilEquiv_cls
assert_no_sorry GL3LLC.RankThree.pairTameWeilEquiv_cls
#print axioms GL3LLC.RankThree.pairWeilEquiv
assert_no_sorry GL3LLC.RankThree.pairWeilEquiv
#print axioms GL3LLC.RankThree.pairWeilEquiv_cls
assert_no_sorry GL3LLC.RankThree.pairWeilEquiv_cls
#print axioms GL3LLC.RankThree.pairTameAutoEquiv
assert_no_sorry GL3LLC.RankThree.pairTameAutoEquiv
#print axioms GL3LLC.RankThree.pairTameAutoEquiv_cls
assert_no_sorry GL3LLC.RankThree.pairTameAutoEquiv_cls
#print axioms GL3LLC.RankThree.pairTameAutoEquiv_scalar
assert_no_sorry GL3LLC.RankThree.pairTameAutoEquiv_scalar
#print axioms GL3LLC.RankThree.pairAutoEquiv
assert_no_sorry GL3LLC.RankThree.pairAutoEquiv
#print axioms GL3LLC.RankThree.pairAutoEquiv_cls
assert_no_sorry GL3LLC.RankThree.pairAutoEquiv_cls
#print axioms GL3LLC.RankThree.pairAutoEquiv_scalar
assert_no_sorry GL3LLC.RankThree.pairAutoEquiv_scalar
#print axioms GL3LLC.RankThree.tame_matching
assert_no_sorry GL3LLC.RankThree.tame_matching
#print axioms GL3LLC.RankThree.tame_match_iff
assert_no_sorry GL3LLC.RankThree.tame_match_iff
#print axioms GL3LLC.RankThree.prime_to_three_supercuspidal
assert_no_sorry GL3LLC.RankThree.prime_to_three_supercuspidal
#print axioms GL3LLC.RankThree.unramified_naive
assert_no_sorry GL3LLC.RankThree.unramified_naive
#print axioms GL3LLC.RankThree.autoEquiv
assert_no_sorry GL3LLC.RankThree.autoEquiv
#print axioms GL3LLC.RankThree.autoEquiv_orbit
assert_no_sorry GL3LLC.RankThree.autoEquiv_orbit
#print axioms GL3LLC.RankThree.unramified_cubic_pairing
assert_no_sorry GL3LLC.RankThree.unramified_cubic_pairing
#print axioms GL3LLC.RankThree.unramified_all_twists
assert_no_sorry GL3LLC.RankThree.unramified_all_twists
#print axioms GL3LLC.RankThree.unramified_graph
assert_no_sorry GL3LLC.RankThree.unramified_graph
#print axioms GL3LLC.RankThree.unramified_unique
assert_no_sorry GL3LLC.RankThree.unramified_unique
#print axioms GL3LLC.RankThree.correspondence_of_counts
assert_no_sorry GL3LLC.RankThree.correspondence_of_counts
#print axioms GL3LLC.RankThree.mixed_existence
assert_no_sorry GL3LLC.RankThree.mixed_existence
#print axioms GL3LLC.RankThree.Match.unramified_iff
assert_no_sorry GL3LLC.RankThree.Match.unramified_iff
#print axioms GL3LLC.RankThree.Auto.eps_cls
assert_no_sorry GL3LLC.RankThree.Auto.eps_cls
#print axioms GL3LLC.RankThree.Auto.swan_cls
assert_no_sorry GL3LLC.RankThree.Auto.swan_cls
#print axioms GL3LLC.RankThree.AutoClass.lower
assert_no_sorry GL3LLC.RankThree.AutoClass.lower
#print axioms GL3LLC.RankThree.AutoClass.three_dvd_swan
assert_no_sorry GL3LLC.RankThree.AutoClass.three_dvd_swan
#print axioms GL3LLC.RankThree.WeilClass.three_dvd_swan
assert_no_sorry GL3LLC.RankThree.WeilClass.three_dvd_swan
#print axioms GL3LLC.RankThree.WeilClass.lower
assert_no_sorry GL3LLC.RankThree.WeilClass.lower
#print axioms GL3LLC.RankThree.Pair.rectifier
assert_no_sorry GL3LLC.RankThree.Pair.rectifier
#print axioms GL3LLC.LocalWeil.exists_galois_inflation
assert_no_sorry GL3LLC.LocalWeil.exists_galois_inflation
#print axioms GL3LLC.RankThree.NormalizedWeil.galois
assert_no_sorry GL3LLC.RankThree.NormalizedWeil.galois
#print axioms GL3LLC.CubicResidueData.exists_normalized_psi
assert_no_sorry GL3LLC.CubicResidueData.exists_normalized_psi
#print axioms GL3LLC.CubicResidueData.exists_conductor_neg_one
assert_no_sorry GL3LLC.CubicResidueData.exists_conductor_neg_one
#print axioms GL3LLC.CubicResidueData.exists_with_residue
assert_no_sorry GL3LLC.CubicResidueData.exists_with_residue
#print axioms GL3LLC.AdditiveScale.transitive
assert_no_sorry GL3LLC.AdditiveScale.transitive
#print axioms GL3LLC.RankThree.scaled_rank_three
assert_no_sorry GL3LLC.RankThree.scaled_rank_three
#print axioms GL3LLC.RankThree.Weil.finite_of_normalized
assert_no_sorry GL3LLC.RankThree.Weil.finite_of_normalized
#print axioms GL3LLC.RankThree.WeilClass.finite_of_normalized
assert_no_sorry GL3LLC.RankThree.WeilClass.finite_of_normalized
#print axioms GL3LLC.RankThree.NormalizedWeil.finite_image
assert_no_sorry GL3LLC.RankThree.NormalizedWeil.finite_image
#print axioms GL3LLC.RankThree.WeilClass.exponent_eq_iff
assert_no_sorry GL3LLC.RankThree.WeilClass.exponent_eq_iff
#print axioms GL3LLC.RankThree.normalizedWeilEquiv
assert_no_sorry GL3LLC.RankThree.normalizedWeilEquiv
#print axioms GL3LLC.RankThree.division_normalized
assert_no_sorry GL3LLC.RankThree.division_normalized
#print axioms GL3LLC.RankThree.mixed_finite_counts
assert_no_sorry GL3LLC.RankThree.mixed_finite_counts
#print axioms GL3LLC.RankThree.mixed_prime_correspondence
assert_no_sorry GL3LLC.RankThree.mixed_prime_correspondence
#print axioms GL3LLC.RankThree.mixed_correspondence
assert_no_sorry GL3LLC.RankThree.mixed_correspondence
#print axioms GL3LLC.RankThree.AutoClass.epsilon_normalized
assert_no_sorry GL3LLC.RankThree.AutoClass.epsilon_normalized
#print axioms GL3LLC.RankThree.Auto.standardEpsilon_cls
assert_no_sorry GL3LLC.RankThree.Auto.standardEpsilon_cls
#print axioms GL3LLC.RankThree.AutoClass.epsilon_scale
assert_no_sorry GL3LLC.RankThree.AutoClass.epsilon_scale
#print axioms GL3LLC.RankThree.WeilClass.epsilon_scale
assert_no_sorry GL3LLC.RankThree.WeilClass.epsilon_scale
#print axioms GL3LLC.RankThree.standardMatch_iff
assert_no_sorry GL3LLC.RankThree.standardMatch_iff
#print axioms GL3LLC.RankThree.Correspondence.twisted_swan
assert_no_sorry GL3LLC.RankThree.Correspondence.twisted_swan
#print axioms GL3LLC.RankThree.StandardMatch.change
assert_no_sorry GL3LLC.RankThree.StandardMatch.change
#print axioms GL3LLC.RankThree.additive_independence
assert_no_sorry GL3LLC.RankThree.additive_independence
#print axioms GL3LLC.RankThree.correspondence_of_graph
assert_no_sorry GL3LLC.RankThree.correspondence_of_graph
#print axioms GL3LLC.RankThree.Correspondence.twisted_factors
assert_no_sorry GL3LLC.RankThree.Correspondence.twisted_factors
#print axioms GL3LLC.RankThree.mixed_supercuspidal
assert_no_sorry GL3LLC.RankThree.mixed_supercuspidal
#print axioms GL3LLC.RankThree.tame_supercuspidal
assert_no_sorry GL3LLC.RankThree.tame_supercuspidal
#print axioms GL3LLC.RankThree.characteristic_zero_supercuspidal
assert_no_sorry GL3LLC.RankThree.characteristic_zero_supercuspidal
#print axioms GL3LLC.RankThree.supercuspidal_of_ne_three
assert_no_sorry GL3LLC.RankThree.supercuspidal_of_ne_three
#print axioms GL3LLC.CloseFields.reduce_surjective
assert_no_sorry GL3LLC.CloseFields.reduce_surjective
#print axioms GL3LLC.CloseFields.reduce_eq_iff
assert_no_sorry GL3LLC.CloseFields.reduce_eq_iff
#print axioms GL3LLC.CloseFields.ord_one_iff_reduction_powers
assert_no_sorry GL3LLC.CloseFields.ord_one_iff_reduction_powers
#print axioms GL3LLC.CloseFields.ord_one_of_matching_reduction
assert_no_sorry GL3LLC.CloseFields.ord_one_of_matching_reduction
#print axioms GL3LLC.CloseFields.exists_proximity
assert_no_sorry GL3LLC.CloseFields.exists_proximity
#print axioms GL3LLC.CloseFields.residue_three
assert_no_sorry GL3LLC.CloseFields.residue_three
#print axioms GL3LLC.CloseFields.Proximity.rel_symm_iff
assert_no_sorry GL3LLC.CloseFields.Proximity.rel_symm_iff
#print axioms GL3LLC.CloseFields.Proximity.rel_uniformizer
assert_no_sorry GL3LLC.CloseFields.Proximity.rel_uniformizer
#print axioms GL3LLC.CloseFields.Proximity.exists_compatibleAdd
assert_no_sorry GL3LLC.CloseFields.Proximity.exists_compatibleAdd
#print axioms GL3LLC.CloseFields.Proximity.CompatibleAdd.shift
assert_no_sorry GL3LLC.CloseFields.Proximity.CompatibleAdd.shift
#print axioms GL3LLC.CloseFields.Proximity.exists_rel
assert_no_sorry GL3LLC.CloseFields.Proximity.exists_rel
#print axioms GL3LLC.CloseFields.Proximity.exists_compatible
assert_no_sorry GL3LLC.CloseFields.Proximity.exists_compatible
#print axioms GL3LLC.CloseFields.Proximity.compatible_unique
assert_no_sorry GL3LLC.CloseFields.Proximity.compatible_unique
#print axioms GL3LLC.CloseFields.Proximity.compatible_conductor
assert_no_sorry GL3LLC.CloseFields.Proximity.compatible_conductor
#print axioms GL3LLC.CloseFields.Proximity.rel_mem_iff
assert_no_sorry GL3LLC.CloseFields.Proximity.rel_mem_iff
#print axioms GL3LLC.CloseFields.Proximity.rel_ord
assert_no_sorry GL3LLC.CloseFields.Proximity.rel_ord
#print axioms GL3LLC.CloseFields.Proximity.rel_one
assert_no_sorry GL3LLC.CloseFields.Proximity.rel_one
#print axioms GL3LLC.CloseFields.Proximity.rel_mul
assert_no_sorry GL3LLC.CloseFields.Proximity.rel_mul
#print axioms GL3LLC.CloseFields.Proximity.lattice_iff
assert_no_sorry GL3LLC.CloseFields.Proximity.lattice_iff
#print axioms GL3LLC.CloseFields.Proximity.unit_iff
assert_no_sorry GL3LLC.CloseFields.Proximity.unit_iff
#print axioms GL3LLC.RankThree.AutoClass.scalar_iff_scalarAt
assert_no_sorry GL3LLC.RankThree.AutoClass.scalar_iff_scalarAt
#print axioms GL3LLC.CloseFields.exists_pointed_approximation
assert_no_sorry GL3LLC.CloseFields.exists_pointed_approximation
#print axioms GL3LLC.CloseFields.finite_counts
assert_no_sorry GL3LLC.CloseFields.finite_counts
#print axioms GL3LLC.CloseFields.Proximity.normalizedWeil
assert_no_sorry GL3LLC.CloseFields.Proximity.normalizedWeil
#print axioms GL3LLC.CloseFields.Proximity.normalizedAuto
assert_no_sorry GL3LLC.CloseFields.Proximity.normalizedAuto
#print axioms GL3LLC.CloseFields.Proximity.pullback
assert_no_sorry GL3LLC.CloseFields.Proximity.pullback
#print axioms GL3LLC.RankThree.match_iff_forall_bounded
assert_no_sorry GL3LLC.RankThree.match_iff_forall_bounded
#print axioms GL3LLC.RankThree.BoundedMatch.swan
assert_no_sorry GL3LLC.RankThree.BoundedMatch.swan
#print axioms GL3LLC.RankThree.BoundedMatch.mono
assert_no_sorry GL3LLC.RankThree.BoundedMatch.mono
#print axioms GL3LLC.RankThree.match_of_bounded
assert_no_sorry GL3LLC.RankThree.match_of_bounded
#print axioms GL3LLC.RankThree.match_of_bounded_twists
assert_no_sorry GL3LLC.RankThree.match_of_bounded_twists
#print axioms GL3LLC.RankThree.WeilClass.swan_unramified_twist
assert_no_sorry GL3LLC.RankThree.WeilClass.swan_unramified_twist
#print axioms GL3LLC.RankThree.equal_bounded
assert_no_sorry GL3LLC.RankThree.equal_bounded
#print axioms GL3LLC.RankThree.equal_positive
assert_no_sorry GL3LLC.RankThree.equal_positive
#print axioms GL3LLC.RankThree.equal_supercuspidal
assert_no_sorry GL3LLC.RankThree.equal_supercuspidal
#print axioms GL3LLC.RankThree.supercuspidal
assert_no_sorry GL3LLC.RankThree.supercuspidal
#print axioms GL3LLC.CloseFields.triple_rep
assert_no_sorry GL3LLC.CloseFields.triple_rep
#print axioms GL3LLC.CloseFields.triple_smul
assert_no_sorry GL3LLC.CloseFields.triple_smul
#print axioms GL3LLC.CloseFields.tripleEpsilon_rep
assert_no_sorry GL3LLC.CloseFields.tripleEpsilon_rep
#print axioms GL3LLC.CloseFields.tripleEpsilon_point
assert_no_sorry GL3LLC.CloseFields.tripleEpsilon_point
#print axioms GL3LLC.CloseFields.tripleFrame_apply
assert_no_sorry GL3LLC.CloseFields.tripleFrame_apply
#print axioms GL3LLC.CloseFields.tripleFrame_reduce
assert_no_sorry GL3LLC.CloseFields.tripleFrame_reduce
#print axioms GL3LLC.CloseFields.tripleEpsilon_frame
assert_no_sorry GL3LLC.CloseFields.tripleEpsilon_frame
#print axioms GL3LLC.CloseFields.laurentIntegers_coe
assert_no_sorry GL3LLC.CloseFields.laurentIntegers_coe
#print axioms GL3LLC.CloseFields.laurentUniformizer_ord
assert_no_sorry GL3LLC.CloseFields.laurentUniformizer_ord
#print axioms GL3LLC.CloseFields.laurentResidue_apply
assert_no_sorry GL3LLC.CloseFields.laurentResidue_apply
#print axioms GL3LLC.CloseFields.laurent_teichmuller
assert_no_sorry GL3LLC.CloseFields.laurent_teichmuller
#print axioms GL3LLC.CloseFields.laurentTrunc_mk
assert_no_sorry GL3LLC.CloseFields.laurentTrunc_mk
#print axioms GL3LLC.CloseFields.Proximity.moduleIso_symm
assert_no_sorry GL3LLC.CloseFields.Proximity.moduleIso_symm
#print axioms GL3LLC.CloseFields.Proximity.moduleIso_frame
assert_no_sorry GL3LLC.CloseFields.Proximity.moduleIso_frame
#print axioms GL3LLC.CloseFields.Proximity.moduleIso_point
assert_no_sorry GL3LLC.CloseFields.Proximity.moduleIso_point
#print axioms GL3LLC.CloseFields.Proximity.moduleIso_smul
assert_no_sorry GL3LLC.CloseFields.Proximity.moduleIso_smul
#print axioms GL3LLC.CloseFields.Proximity.moduleIso_mul
assert_no_sorry GL3LLC.CloseFields.Proximity.moduleIso_mul
#print axioms GL3LLC.CloseFields.Proximity.epsilon_moduleIso
assert_no_sorry GL3LLC.CloseFields.Proximity.epsilon_moduleIso
#print axioms GL3LLC.CloseFields.Proximity.moduleIso_unique
assert_no_sorry GL3LLC.CloseFields.Proximity.moduleIso_unique
#print axioms GL3LLC.CloseFields.laurentProximity_left
assert_no_sorry GL3LLC.CloseFields.laurentProximity_left
#print axioms GL3LLC.CloseFields.laurentProximity_right
assert_no_sorry GL3LLC.CloseFields.laurentProximity_right
#print axioms GL3LLC.CloseFields.laurentProximity_uniformizer
assert_no_sorry GL3LLC.CloseFields.laurentProximity_uniformizer
#print axioms GL3LLC.CloseFields.laurentProximity_teichmuller
assert_no_sorry GL3LLC.CloseFields.laurentProximity_teichmuller
#print axioms GL3LLC.RankThree.Correspondence.match_iff
assert_no_sorry GL3LLC.RankThree.Correspondence.match_iff
#print axioms GL3LLC.RankThree.Correspondence.untwist_iff
assert_no_sorry GL3LLC.RankThree.Correspondence.untwist_iff
#print axioms GL3LLC.RankThree.Correspondence.untwist_independent
assert_no_sorry GL3LLC.RankThree.Correspondence.untwist_independent
#print axioms GL3LLC.RankThree.Correspondence.cubic
assert_no_sorry GL3LLC.RankThree.Correspondence.cubic
#print axioms GL3LLC.RankThree.Correspondence.cubic_untwist
assert_no_sorry GL3LLC.RankThree.Correspondence.cubic_untwist
#print axioms GL3LLC.RankThree.Correspondence.cubic_independent
assert_no_sorry GL3LLC.RankThree.Correspondence.cubic_independent
#print axioms GL3LLC.RankThree.Correspondence.essentially_tame
assert_no_sorry GL3LLC.RankThree.Correspondence.essentially_tame
#print axioms GL3LLC.RankThree.Correspondence.prime_to_three
assert_no_sorry GL3LLC.RankThree.Correspondence.prime_to_three
#print axioms GL3LLC.RankThree.Correspondence.rectified_pair
assert_no_sorry GL3LLC.RankThree.Correspondence.rectified_pair
#print axioms GL3LLC.RankThree.Correspondence.unramified_cubic
assert_no_sorry GL3LLC.RankThree.Correspondence.unramified_cubic
#print axioms GL3LLC.RankThree.Correspondence.unramified_orbit
assert_no_sorry GL3LLC.RankThree.Correspondence.unramified_orbit
#print axioms GL3LLC.RankThree.Correspondence.lower
assert_no_sorry GL3LLC.RankThree.Correspondence.lower
#print axioms GL3LLC.RankThree.Correspondence.mixed_minimal
assert_no_sorry GL3LLC.RankThree.Correspondence.mixed_minimal
#print axioms GL3LLC.RankThree.Correspondence.mixed_untwist
assert_no_sorry GL3LLC.RankThree.Correspondence.mixed_untwist
#print axioms GL3LLC.Full.degree_mul
assert_no_sorry GL3LLC.Full.degree_mul
#print axioms GL3LLC.Full.Parameter.Isomorphic.standardL_eq
assert_no_sorry GL3LLC.Full.Parameter.Isomorphic.standardL_eq
#print axioms GL3LLC.Full.Parameter.Isomorphic.correction_eq
assert_no_sorry GL3LLC.Full.Parameter.Isomorphic.correction_eq
#print axioms GL3LLC.Full.Parameter.Split.dim_eq
assert_no_sorry GL3LLC.Full.Parameter.Split.dim_eq
#print axioms GL3LLC.Full.Parameter.Split.standardL_eq
assert_no_sorry GL3LLC.Full.Parameter.Split.standardL_eq
#print axioms GL3LLC.Full.Parameter.Split.correction_eq
assert_no_sorry GL3LLC.Full.Parameter.Split.correction_eq
#print axioms GL3LLC.Full.degree_zero_iff
assert_no_sorry GL3LLC.Full.degree_zero_iff
#print axioms GL3LLC.Full.ofThree_dim
assert_no_sorry GL3LLC.Full.ofThree_dim
#print axioms GL3LLC.Full.ofThree_det
assert_no_sorry GL3LLC.Full.ofThree_det
#print axioms GL3LLC.Full.ofThree_standardL
assert_no_sorry GL3LLC.Full.ofThree_standardL
#print axioms GL3LLC.Full.ofThree_twist
assert_no_sorry GL3LLC.Full.ofThree_twist
#print axioms GL3LLC.Full.ofTwo_dim
assert_no_sorry GL3LLC.Full.ofTwo_dim
#print axioms GL3LLC.Full.ofTwo_det
assert_no_sorry GL3LLC.Full.ofTwo_det
#print axioms GL3LLC.Full.ofTwo_standardL
assert_no_sorry GL3LLC.Full.ofTwo_standardL
#print axioms GL3LLC.Full.ofTwo_twist
assert_no_sorry GL3LLC.Full.ofTwo_twist
#print axioms GL3LLC.Full.plain_standardL
assert_no_sorry GL3LLC.Full.plain_standardL
#print axioms GL3LLC.Full.plain_iso
assert_no_sorry GL3LLC.Full.plain_iso
#print axioms GL3LLC.Full.plain_twist
assert_no_sorry GL3LLC.Full.plain_twist
#print axioms GL3LLC.Full.special_N_zero_iff
assert_no_sorry GL3LLC.Full.special_N_zero_iff
#print axioms GL3LLC.Full.special_dim
assert_no_sorry GL3LLC.Full.special_dim
#print axioms GL3LLC.Full.special_det
assert_no_sorry GL3LLC.Full.special_det
#print axioms GL3LLC.Full.special_twist
assert_no_sorry GL3LLC.Full.special_twist
#print axioms GL3LLC.Full.special_fixed
assert_no_sorry GL3LLC.Full.special_fixed
#print axioms GL3LLC.Full.special_no_fixed
assert_no_sorry GL3LLC.Full.special_no_fixed
#print axioms GL3LLC.Full.special_standardL
assert_no_sorry GL3LLC.Full.special_standardL
#print axioms GL3LLC.Full.special_correction
assert_no_sorry GL3LLC.Full.special_correction
#print axioms GL3LLC.Full.Decomposes.dim
assert_no_sorry GL3LLC.Full.Decomposes.dim
#print axioms GL3LLC.Full.Decomposes.twist
assert_no_sorry GL3LLC.Full.Decomposes.twist
#print axioms GL3LLC.Full.Decomposes.det
assert_no_sorry GL3LLC.Full.Decomposes.det
#print axioms GL3LLC.Full.Decomposes.standardL
assert_no_sorry GL3LLC.Full.Decomposes.standardL
#print axioms GL3LLC.Full.WBlock.dim_parameter
assert_no_sorry GL3LLC.Full.WBlock.dim_parameter
#print axioms GL3LLC.Full.WBlock.twist_parameter
assert_no_sorry GL3LLC.Full.WBlock.twist_parameter
#print axioms GL3LLC.Full.geometric_exists
assert_no_sorry GL3LLC.Full.geometric_exists
#print axioms GL3LLC.Full.Parameter.Isomorphic.det_eq
assert_no_sorry GL3LLC.Full.Parameter.Isomorphic.det_eq
#print axioms GL3LLC.Full.Parameter.Isomorphic.twist
assert_no_sorry GL3LLC.Full.Parameter.Isomorphic.twist
#print axioms GL3LLC.Full.Parameter.Split.twist
assert_no_sorry GL3LLC.Full.Parameter.Split.twist
#print axioms GL3LLC.Full.Parameter.Split.det_eq
assert_no_sorry GL3LLC.Full.Parameter.Split.det_eq
#print axioms GL3LLC.RankTwo.WeilClass.twist_twist
assert_no_sorry GL3LLC.RankTwo.WeilClass.twist_twist
#print axioms GL3LLC.RankTwo.WeilClass.det_twist
assert_no_sorry GL3LLC.RankTwo.WeilClass.det_twist
#print axioms GL3LLC.RankTwo.WeilClass.standardL_twist
assert_no_sorry GL3LLC.RankTwo.WeilClass.standardL_twist
#print axioms GL3LLC.Full.ofSuper_twist
assert_no_sorry GL3LLC.Full.ofSuper_twist
#print axioms GL3LLC.Full.ofSuper_scalar
assert_no_sorry GL3LLC.Full.ofSuper_scalar
#print axioms GL3LLC.Full.mem_range_ofSuper_iff
assert_no_sorry GL3LLC.Full.mem_range_ofSuper_iff
#print axioms GL3LLC.Full.weight_sum
assert_no_sorry GL3LLC.Full.weight_sum
#print axioms GL3LLC.Full.weight_sum_initial
assert_no_sorry GL3LLC.Full.weight_sum_initial
#print axioms GL3LLC.Full.weight_prod
assert_no_sorry GL3LLC.Full.weight_prod
#print axioms GL3LLC.Full.correction_prod
assert_no_sorry GL3LLC.Full.correction_prod
#print axioms GL3LLC.Full.chainMultiplicity_eq
assert_no_sorry GL3LLC.Full.chainMultiplicity_eq
#print axioms GL3LLC.Full.chains_equiv_of_rank_eq
assert_no_sorry GL3LLC.Full.chains_equiv_of_rank_eq
#print axioms GL3LLC.Full.specialShift_nil
assert_no_sorry GL3LLC.Full.specialShift_nil
#print axioms GL3LLC.Full.characterEps_eq
assert_no_sorry GL3LLC.Full.characterEps_eq
#print axioms GL3LLC.Full.segmentEps_zero
assert_no_sorry GL3LLC.Full.segmentEps_zero
#print axioms GL3LLC.Full.possible_sizes
assert_no_sorry GL3LLC.Full.possible_sizes
#print axioms GL3LLC.Full.exists_ordered
assert_no_sorry GL3LLC.Full.exists_ordered
#print axioms GL3LLC.Full.Ordered.twist
assert_no_sorry GL3LLC.Full.Ordered.twist
#print axioms GL3LLC.Full.IrrClass.twist_twist
assert_no_sorry GL3LLC.Full.IrrClass.twist_twist
#print axioms GL3LLC.Full.IrrClass.twist_one
assert_no_sorry GL3LLC.Full.IrrClass.twist_one
#print axioms GL3LLC.Full.IrrClass.scalar_twist
assert_no_sorry GL3LLC.Full.IrrClass.scalar_twist
#print axioms GL3LLC.Full.IrrClass.cuspidal_twist
assert_no_sorry GL3LLC.Full.IrrClass.cuspidal_twist
#print axioms GL3LLC.Full.ABlock.Scalar.unique
assert_no_sorry GL3LLC.Full.ABlock.Scalar.unique
#print axioms GL3LLC.Full.ABlock.Scalar.twist
assert_no_sorry GL3LLC.Full.ABlock.Scalar.twist
#print axioms GL3LLC.Full.ABlock.Scalar.omega_eq
assert_no_sorry GL3LLC.Full.ABlock.Scalar.omega_eq
#print axioms GL3LLC.Full.ABlock.Scalar.exponent_twist
assert_no_sorry GL3LLC.Full.ABlock.Scalar.exponent_twist
#print axioms GL3LLC.Full.Blocks.equiv_single
assert_no_sorry GL3LLC.Full.Blocks.equiv_single
#print axioms GL3LLC.Full.Blocks.shapes
assert_no_sorry GL3LLC.Full.Blocks.shapes
#print axioms GL3LLC.Full.Blocks.not_mem_range_single_iff
assert_no_sorry GL3LLC.Full.Blocks.not_mem_range_single_iff
#print axioms GL3LLC.Full.Blocks.single_injective
assert_no_sorry GL3LLC.Full.Blocks.single_injective
#print axioms GL3LLC.RankTwo.AutoClass.twist_twist
assert_no_sorry GL3LLC.RankTwo.AutoClass.twist_twist
#print axioms GL3LLC.RankTwo.AutoClass.scalar_twist
assert_no_sorry GL3LLC.RankTwo.AutoClass.scalar_twist
#print axioms GL3LLC.Full.ofThree_eps
assert_no_sorry GL3LLC.Full.ofThree_eps
#print axioms GL3LLC.Full.ofTwo_eps
assert_no_sorry GL3LLC.Full.ofTwo_eps
#print axioms GL3LLC.Full.plain_eps
assert_no_sorry GL3LLC.Full.plain_eps
#print axioms GL3LLC.Full.semisimple_of_irreducible
assert_no_sorry GL3LLC.Full.semisimple_of_irreducible
#print axioms GL3LLC.Full.special_eps
assert_no_sorry GL3LLC.Full.special_eps
#print axioms GL3LLC.Full.blocks_spec
assert_no_sorry GL3LLC.Full.blocks_spec
#print axioms GL3LLC.Full.blocks_twist
assert_no_sorry GL3LLC.Full.blocks_twist
#print axioms GL3LLC.Full.blocks_det
assert_no_sorry GL3LLC.Full.blocks_det
#print axioms GL3LLC.Full.blocks_standardL
assert_no_sorry GL3LLC.Full.blocks_standardL
#print axioms GL3LLC.Full.blocks_irreducible
assert_no_sorry GL3LLC.Full.blocks_irreducible
#print axioms GL3LLC.Full.blocks_eps
assert_no_sorry GL3LLC.Full.blocks_eps
#print axioms GL3LLC.Full.Parameter.Isomorphic.eps_eq
assert_no_sorry GL3LLC.Full.Parameter.Isomorphic.eps_eq
#print axioms GL3LLC.Full.Parameter.Split.eps_eq
assert_no_sorry GL3LLC.Full.Parameter.Split.eps_eq
#print axioms GL3LLC.Full.Decomposes.eps
assert_no_sorry GL3LLC.Full.Decomposes.eps
#print axioms GL3LLC.RankTwo.ll_spec
assert_no_sorry GL3LLC.RankTwo.ll_spec
#print axioms GL3LLC.RankTwo.twisted_factors
assert_no_sorry GL3LLC.RankTwo.twisted_factors
#print axioms GL3LLC.Full.ll₃_spec
assert_no_sorry GL3LLC.Full.ll₃_spec
#print axioms GL3LLC.Full.ll₃_match
assert_no_sorry GL3LLC.Full.ll₃_match
#print axioms GL3LLC.Full.ll₃_scalar
assert_no_sorry GL3LLC.Full.ll₃_scalar
#print axioms GL3LLC.Full.ll₃_twist
assert_no_sorry GL3LLC.Full.ll₃_twist
#print axioms GL3LLC.Full.ll₃_eps
assert_no_sorry GL3LLC.Full.ll₃_eps
#print axioms GL3LLC.Full.segmentMap_twist
assert_no_sorry GL3LLC.Full.segmentMap_twist
#print axioms GL3LLC.Full.matchData_val
assert_no_sorry GL3LLC.Full.matchData_val
#print axioms GL3LLC.Full.matchData_twist
assert_no_sorry GL3LLC.Full.matchData_twist
#print axioms GL3LLC.Full.borel_det
assert_no_sorry GL3LLC.Full.borel_det
#print axioms GL3LLC.Full.upper21_det
assert_no_sorry GL3LLC.Full.upper21_det
#print axioms GL3LLC.Full.upper12_det
assert_no_sorry GL3LLC.Full.upper12_det
#print axioms GL3LLC.Full.borel_scalar
assert_no_sorry GL3LLC.Full.borel_scalar
#print axioms GL3LLC.Full.upper21_scalar
assert_no_sorry GL3LLC.Full.upper21_scalar
#print axioms GL3LLC.Full.upper12_scalar
assert_no_sorry GL3LLC.Full.upper12_scalar
#print axioms GL3LLC.Full.halfBorel_scalar
assert_no_sorry GL3LLC.Full.halfBorel_scalar
#print axioms GL3LLC.Full.half21_scalar
assert_no_sorry GL3LLC.Full.half21_scalar
#print axioms GL3LLC.Full.half12_scalar
assert_no_sorry GL3LLC.Full.half12_scalar
#print axioms GL3LLC.Full.IndQuotient.scalar
assert_no_sorry GL3LLC.Full.IndQuotient.scalar
#print axioms GL3LLC.Full.IndQuotient.twist
assert_no_sorry GL3LLC.Full.IndQuotient.twist
#print axioms GL3LLC.Full.indTwistEquiv_apply
assert_no_sorry GL3LLC.Full.indTwistEquiv_apply
#print axioms GL3LLC.Full.indTwistEquiv_translate
assert_no_sorry GL3LLC.Full.indTwistEquiv_translate
#print axioms GL3LLC.Full.chars_scalar
assert_no_sorry GL3LLC.Full.chars_scalar
#print axioms GL3LLC.Full.chars_twist
assert_no_sorry GL3LLC.Full.chars_twist
#print axioms GL3LLC.Full.pair21_scalar
assert_no_sorry GL3LLC.Full.pair21_scalar
#print axioms GL3LLC.Full.pair12_scalar
assert_no_sorry GL3LLC.Full.pair12_scalar
#print axioms GL3LLC.Full.pair21_twist
assert_no_sorry GL3LLC.Full.pair21_twist
#print axioms GL3LLC.Full.pair12_twist
assert_no_sorry GL3LLC.Full.pair12_twist
#print axioms GL3LLC.Full.stTwo_scalar
assert_no_sorry GL3LLC.Full.stTwo_scalar
#print axioms GL3LLC.Full.IsSteinberg.scalar
assert_no_sorry GL3LLC.Full.IsSteinberg.scalar
#print axioms GL3LLC.Full.QuotientOf.twist
assert_no_sorry GL3LLC.Full.QuotientOf.twist
#print axioms GL3LLC.Full.Steinberg.mem_parabolic
assert_no_sorry GL3LLC.Full.Steinberg.mem_parabolic
#print axioms GL3LLC.Full.Steinberg.borel_le_parabolic
assert_no_sorry GL3LLC.Full.Steinberg.borel_le_parabolic
#print axioms GL3LLC.Full.Steinberg.relations_two
assert_no_sorry GL3LLC.Full.Steinberg.relations_two
#print axioms GL3LLC.Full.Steinberg.relations_three
assert_no_sorry GL3LLC.Full.Steinberg.relations_three
#print axioms GL3LLC.Full.Steinberg.relations_stable
assert_no_sorry GL3LLC.Full.Steinberg.relations_stable
#print axioms GL3LLC.Full.Steinberg.rep_mk
assert_no_sorry GL3LLC.Full.Steinberg.rep_mk
#print axioms GL3LLC.Full.Steinberg.smooth
assert_no_sorry GL3LLC.Full.Steinberg.smooth
#print axioms GL3LLC.Full.Steinberg.scalar
assert_no_sorry GL3LLC.Full.Steinberg.scalar
#print axioms GL3LLC.Full.Steinberg.smooth_two
assert_no_sorry GL3LLC.Full.Steinberg.smooth_two
#print axioms GL3LLC.Full.Steinberg.smooth_three
assert_no_sorry GL3LLC.Full.Steinberg.smooth_three
#print axioms GL3LLC.Full.quotient_iff
assert_no_sorry GL3LLC.Full.quotient_iff
#print axioms GL3LLC.Full.quotient_spec
assert_no_sorry GL3LLC.Full.quotient_spec
#print axioms GL3LLC.Full.quotient_unique
assert_no_sorry GL3LLC.Full.quotient_unique
#print axioms GL3LLC.Full.J_single
assert_no_sorry GL3LLC.Full.J_single
#print axioms GL3LLC.Full.J_factors
assert_no_sorry GL3LLC.Full.J_factors
#print axioms GL3LLC.Full.segmentMap_scalar
assert_no_sorry GL3LLC.Full.segmentMap_scalar
#print axioms GL3LLC.Full.ABlock.exists_scalar
assert_no_sorry GL3LLC.Full.ABlock.exists_scalar
#print axioms GL3LLC.Full.ABlock.omega_spec
assert_no_sorry GL3LLC.Full.ABlock.omega_spec
#print axioms GL3LLC.Full.omega_line
assert_no_sorry GL3LLC.Full.omega_line
#print axioms GL3LLC.Full.segmentMap_omega
assert_no_sorry GL3LLC.Full.segmentMap_omega
#print axioms GL3LLC.Full.segmentMap_standardL
assert_no_sorry GL3LLC.Full.segmentMap_standardL
#print axioms GL3LLC.Full.matchData_omega
assert_no_sorry GL3LLC.Full.matchData_omega
#print axioms GL3LLC.Full.matchData_standardL
assert_no_sorry GL3LLC.Full.matchData_standardL
#print axioms GL3LLC.Full.QuotientOf.scalar
assert_no_sorry GL3LLC.Full.QuotientOf.scalar
#print axioms GL3LLC.Full.segmentMap_eps
assert_no_sorry GL3LLC.Full.segmentMap_eps
#print axioms GL3LLC.Full.matchData_eps
assert_no_sorry GL3LLC.Full.matchData_eps
#print axioms GL3LLC.Full.J_scalar
assert_no_sorry GL3LLC.Full.J_scalar
#print axioms GL3LLC.Full.J_twist
assert_no_sorry GL3LLC.Full.J_twist
#print axioms GL3LLC.Full.prescribed_iff
assert_no_sorry GL3LLC.Full.prescribed_iff
#print axioms GL3LLC.Full.LL_prescribed
assert_no_sorry GL3LLC.Full.LL_prescribed
#print axioms GL3LLC.Full.LL_irreducible
assert_no_sorry GL3LLC.Full.LL_irreducible
#print axioms GL3LLC.Full.LL_supercuspidal_iff
assert_no_sorry GL3LLC.Full.LL_supercuspidal_iff
#print axioms GL3LLC.Full.LL_scalar
assert_no_sorry GL3LLC.Full.LL_scalar
#print axioms GL3LLC.Full.LL_twist
assert_no_sorry GL3LLC.Full.LL_twist
#print axioms GL3LLC.Full.LL_cuspidal_iff
assert_no_sorry GL3LLC.Full.LL_cuspidal_iff
#print axioms GL3LLC.Full.LL_nonsupercuspidal
assert_no_sorry GL3LLC.Full.LL_nonsupercuspidal
#print axioms GL3LLC.Full.LL_admissible
assert_no_sorry GL3LLC.Full.LL_admissible
#print axioms GL3LLC.Full.LL_factors
assert_no_sorry GL3LLC.Full.LL_factors
#print axioms GL3LLC.Full.LL_twisted_factors
assert_no_sorry GL3LLC.Full.LL_twisted_factors
#print axioms GL3LLC.Full.full_GL3_correspondence
assert_no_sorry GL3LLC.Full.full_GL3_correspondence
#print axioms GL3LLC.IwahoriNormalizer.HasShift.mul
assert_no_sorry GL3LLC.IwahoriNormalizer.HasShift.mul
#print axioms GL3LLC.IwahoriNormalizer.HasShift.zpow
assert_no_sorry GL3LLC.IwahoriNormalizer.HasShift.zpow
#print axioms GL3LLC.IwahoriNormalizer.HasShift.order
assert_no_sorry GL3LLC.IwahoriNormalizer.HasShift.order
#print axioms GL3LLC.IwahoriNormalizer.HasShift.conj_U
assert_no_sorry GL3LLC.IwahoriNormalizer.HasShift.conj_U
#print axioms GL3LLC.IwahoriNormalizer.shift_layer
assert_no_sorry GL3LLC.IwahoriNormalizer.shift_layer
#print axioms GL3LLC.IwahoriNormalizer.shift_cube
assert_no_sorry GL3LLC.IwahoriNormalizer.shift_cube
#print axioms GL3LLC.IwahoriNormalizer.normal_form
assert_no_sorry GL3LLC.IwahoriNormalizer.normal_form
#print axioms GL3LLC.IwahoriNormalizer.normal_form_unique
assert_no_sorry GL3LLC.IwahoriNormalizer.normal_form_unique
#print axioms GL3LLC.IwahoriNormalizer.index_U
assert_no_sorry GL3LLC.IwahoriNormalizer.index_U
#print axioms GL3LLC.IwahoriNormalizer.index_I_one
assert_no_sorry GL3LLC.IwahoriNormalizer.index_I_one
#print axioms GL3LLC.IwahoriNormalizer.index_step
assert_no_sorry GL3LLC.IwahoriNormalizer.index_step
#print axioms GL3LLC.IwahoriNormalizer.degreeMod_surjective
assert_no_sorry GL3LLC.IwahoriNormalizer.degreeMod_surjective
#print axioms GL3LLC.IwahoriNormalizer.denominator_I
assert_no_sorry GL3LLC.IwahoriNormalizer.denominator_I
#print axioms GL3LLC.IwahoriNormalizer.card_Kbar
assert_no_sorry GL3LLC.IwahoriNormalizer.card_Kbar
#print axioms GL3LLC.IwahoriNormalizer.finite_Kbar
assert_no_sorry GL3LLC.IwahoriNormalizer.finite_Kbar
#print axioms GL3LLC.IwahoriNormalizer.card_Hbar
assert_no_sorry GL3LLC.IwahoriNormalizer.card_Hbar
#print axioms GL3LLC.IwahoriNormalizer.projectU_ker
assert_no_sorry GL3LLC.IwahoriNormalizer.projectU_ker
#print axioms GL3LLC.IwahoriNormalizer.digitHom_spec
assert_no_sorry GL3LLC.IwahoriNormalizer.digitHom_spec
#print axioms GL3LLC.IwahoriNormalizer.digitHom_ker
assert_no_sorry GL3LLC.IwahoriNormalizer.digitHom_ker
#print axioms GL3LLC.IwahoriNormalizer.digitHom_surjective
assert_no_sorry GL3LLC.IwahoriNormalizer.digitHom_surjective
#print axioms GL3LLC.IwahoriNormalizer.digitHom_conj_K
assert_no_sorry GL3LLC.IwahoriNormalizer.digitHom_conj_K
#print axioms GL3LLC.IwahoriNormalizer.bruhat_U
assert_no_sorry GL3LLC.IwahoriNormalizer.bruhat_U
#print axioms GL3LLC.IwahoriNormalizer.monomial_mem_K
assert_no_sorry GL3LLC.IwahoriNormalizer.monomial_mem_K
#print axioms GL3LLC.IwahoriNormalizer.mem_K_iff_normalizes
assert_no_sorry GL3LLC.IwahoriNormalizer.mem_K_iff_normalizes
#print axioms GL3LLC.IwahoriNormalizer.isOpen_K
assert_no_sorry GL3LLC.IwahoriNormalizer.isOpen_K
#print axioms GL3LLC.IwahoriNormalizer.compact_mod_center_K
assert_no_sorry GL3LLC.IwahoriNormalizer.compact_mod_center_K
#print axioms GL3LLC.IwahoriNormalizer.barDigit
assert_no_sorry GL3LLC.IwahoriNormalizer.barDigit
#print axioms GL3LLC.IwahoriNormalizer.barChar_apply
assert_no_sorry GL3LLC.IwahoriNormalizer.barChar_apply
#print axioms GL3LLC.IwahoriNormalizer.card_regularChars
assert_no_sorry GL3LLC.IwahoriNormalizer.card_regularChars
#print axioms GL3LLC.IwahoriNormalizer.regularChars_eq
assert_no_sorry GL3LLC.IwahoriNormalizer.regularChars_eq
#print axioms GL3LLC.IwahoriNormalizer.gradedChar_on_entries
assert_no_sorry GL3LLC.IwahoriNormalizer.gradedChar_on_entries
#print axioms GL3LLC.IwahoriNormalizer.regular_mem_K
assert_no_sorry GL3LLC.IwahoriNormalizer.regular_mem_K
#print axioms GL3LLC.IwahoriNormalizer.gradedChar_trace
assert_no_sorry GL3LLC.IwahoriNormalizer.gradedChar_trace
#print axioms GL3LLC.IwahoriNormalizer.regular_coset_shift
assert_no_sorry GL3LLC.IwahoriNormalizer.regular_coset_shift
#print axioms GL3LLC.IwahoriNormalizer.shift_regular
assert_no_sorry GL3LLC.IwahoriNormalizer.shift_regular
#print axioms GL3LLC.IwahoriFixedEquality.eigenfunctional
assert_no_sorry GL3LLC.IwahoriFixedEquality.eigenfunctional
#print axioms GL3LLC.IwahoriFixedEquality.exists_coefficient
assert_no_sorry GL3LLC.IwahoriFixedEquality.exists_coefficient
#print axioms GL3LLC.ExactUnitCharacters.card
assert_no_sorry GL3LLC.ExactUnitCharacters.card
#print axioms GL3LLC.ExactUnitCharacters.restrictEquiv
assert_no_sorry GL3LLC.ExactUnitCharacters.restrictEquiv
#print axioms GL3LLC.ExactUnitCharacters.card_normalized
assert_no_sorry GL3LLC.ExactUnitCharacters.card_normalized
#print axioms GL3LLC.ExactUnitCharacters.restrict_eq_iff_norm_twist
assert_no_sorry GL3LLC.ExactUnitCharacters.restrict_eq_iff_norm_twist
#print axioms GL3LLC.BoundedUnitCharacters.card
assert_no_sorry GL3LLC.BoundedUnitCharacters.card
#print axioms GL3LLC.BoundedUnitCharacters.extend
assert_no_sorry GL3LLC.BoundedUnitCharacters.extend
#print axioms GL3LLC.IwahoriNormalizer.swan_of_regular
assert_no_sorry GL3LLC.IwahoriNormalizer.swan_of_regular
#print axioms GL3LLC.IwahoriFixedEquality.swan_of_phase
assert_no_sorry GL3LLC.IwahoriFixedEquality.swan_of_phase
#print axioms GL3LLC.IwahoriFixedEquality.swan_eq
assert_no_sorry GL3LLC.IwahoriFixedEquality.swan_eq
#print axioms GL3LLC.RankThree.normalizedWeil_card_orbits
assert_no_sorry GL3LLC.RankThree.normalizedWeil_card_orbits
#print axioms GL3LLC.RankThree.WeilClass.normalizedOrbit_card
assert_no_sorry GL3LLC.RankThree.WeilClass.normalizedOrbit_card
#print axioms GL3LLC.RankThree.WeilClass.unramified_twist_injective
assert_no_sorry GL3LLC.RankThree.WeilClass.unramified_twist_injective
#print axioms GL3LLC.RankThree.normalizedWeilEquivOrbits
assert_no_sorry GL3LLC.RankThree.normalizedWeilEquivOrbits
#print axioms GL3LLC.IwahoriNormalizer.shift_charpoly_irreducible
assert_no_sorry GL3LLC.IwahoriNormalizer.shift_charpoly_irreducible
#print axioms GL3LLC.IwahoriNormalizer.shift_minpoly
assert_no_sorry GL3LLC.IwahoriNormalizer.shift_minpoly
#print axioms GL3LLC.IwahoriNormalizer.shift_isField
assert_no_sorry GL3LLC.IwahoriNormalizer.shift_isField
#print axioms GL3LLC.IwahoriNormalizer.shift_finrank
assert_no_sorry GL3LLC.IwahoriNormalizer.shift_finrank
#print axioms GL3LLC.IwahoriNormalizer.shift_norm
assert_no_sorry GL3LLC.IwahoriNormalizer.shift_norm
#print axioms GL3LLC.IwahoriNormalizer.shift_local
assert_no_sorry GL3LLC.IwahoriNormalizer.shift_local
#print axioms GL3LLC.IwahoriNormalizer.fieldLayer_le_K
assert_no_sorry GL3LLC.IwahoriNormalizer.fieldLayer_le_K
#print axioms GL3LLC.IwahoriNormalizer.fieldLayer_index
assert_no_sorry GL3LLC.IwahoriNormalizer.fieldLayer_index
#print axioms GL3LLC.IwahoriNormalizer.fieldLayer_unit_index
assert_no_sorry GL3LLC.IwahoriNormalizer.fieldLayer_unit_index
#print axioms GL3LLC.IwahoriNormalizer.regularChars_stable
assert_no_sorry GL3LLC.IwahoriNormalizer.regularChars_stable
#print axioms GL3LLC.IwahoriNormalizer.regularClass_sum_squares
assert_no_sorry GL3LLC.IwahoriNormalizer.regularClass_sum_squares
#print axioms GL3LLC.IwahoriNormalizer.card_regularClass
assert_no_sorry GL3LLC.IwahoriNormalizer.card_regularClass
#print axioms GL3LLC.IwahoriNormalizer.inflate_irr
assert_no_sorry GL3LLC.IwahoriNormalizer.inflate_irr
#print axioms GL3LLC.IwahoriNormalizer.regular_vector_iff
assert_no_sorry GL3LLC.IwahoriNormalizer.regular_vector_iff
#print axioms GL3LLC.IwahoriNormalizer.intertwining_regular
assert_no_sorry GL3LLC.IwahoriNormalizer.intertwining_regular
#print axioms GL3LLC.IwahoriNormalizer.induction_injective
assert_no_sorry GL3LLC.IwahoriNormalizer.induction_injective
#print axioms GL3LLC.IwahoriNormalizer.induction_scalar
assert_no_sorry GL3LLC.IwahoriNormalizer.induction_scalar
#print axioms GL3LLC.IwahoriNormalizer.normal_fixed
assert_no_sorry GL3LLC.IwahoriNormalizer.normal_fixed
#print axioms GL3LLC.IwahoriNormalizer.scalar_on_type
assert_no_sorry GL3LLC.IwahoriNormalizer.scalar_on_type
#print axioms GL3LLC.VectorInduction.transitivity_vector
assert_no_sorry GL3LLC.VectorInduction.transitivity_vector
#print axioms GL3LLC.VectorInduction.finiteDimensional_intermediate
assert_no_sorry GL3LLC.VectorInduction.finiteDimensional_intermediate
#print axioms GL3LLC.VectorInduction.finrank_intermediate
assert_no_sorry GL3LLC.VectorInduction.finrank_intermediate
#print axioms GL3LLC.VectorInduction.intertwines_of_equiv
assert_no_sorry GL3LLC.VectorInduction.intertwines_of_equiv
#print axioms GL3LLC.VectorInduction.equiv_of_intertwines
assert_no_sorry GL3LLC.VectorInduction.equiv_of_intertwines
#print axioms GL3LLC.VectorInduction.irreducible_of_induced
assert_no_sorry GL3LLC.VectorInduction.irreducible_of_induced
#print axioms GL3LLC.VectorInduction.irreducible_quotient
assert_no_sorry GL3LLC.VectorInduction.irreducible_quotient
#print axioms GL3LLC.VectorInduction.includeOne_comm
assert_no_sorry GL3LLC.VectorInduction.includeOne_comm
#print axioms GL3LLC.FiniteIrreducible.Class.independent
assert_no_sorry GL3LLC.FiniteIrreducible.Class.independent
#print axioms GL3LLC.FiniteIrreducible.character_expansion
assert_no_sorry GL3LLC.FiniteIrreducible.character_expansion
#print axioms GL3LLC.FiniteIrreducible.regular_sum
assert_no_sorry GL3LLC.FiniteIrreducible.regular_sum
#print axioms GL3LLC.FiniteIrreducible.projector_trace
assert_no_sorry GL3LLC.FiniteIrreducible.projector_trace
#print axioms GL3LLC.FiniteIrreducible.regular_cls_iff
assert_no_sorry GL3LLC.FiniteIrreducible.regular_cls_iff
#print axioms GL3LLC.FiniteIrreducible.regular_sum_squares
assert_no_sorry GL3LLC.FiniteIrreducible.regular_sum_squares
#print axioms GL3LLC.FiniteIrreducible.regular_block_count
assert_no_sorry GL3LLC.FiniteIrreducible.regular_block_count
#print axioms GL3LLC.CubicParameter.typeJ_index
assert_no_sorry GL3LLC.CubicParameter.typeJ_index
#print axioms GL3LLC.CloseFields.Proximity.restrict_apply
assert_no_sorry GL3LLC.CloseFields.Proximity.restrict_apply
#print axioms GL3LLC.CloseFields.Proximity.residueEquiv_apply
assert_no_sorry GL3LLC.CloseFields.Proximity.residueEquiv_apply
#print axioms GL3LLC.CloseFields.Proximity.residueCard_eq
assert_no_sorry GL3LLC.CloseFields.Proximity.residueCard_eq
#print axioms GL3LLC.CloseFields.Proximity.compatible_restrict
assert_no_sorry GL3LLC.CloseFields.Proximity.compatible_restrict
#print axioms GL3LLC.CloseFields.Proximity.compatibleAdd_restrict
assert_no_sorry GL3LLC.CloseFields.Proximity.compatibleAdd_restrict
#print axioms GL3LLC.CloseFields.Proximity.Entry.lift
assert_no_sorry GL3LLC.CloseFields.Proximity.Entry.lift
#print axioms GL3LLC.CloseFields.Proximity.Entry.mem_iff
assert_no_sorry GL3LLC.CloseFields.Proximity.Entry.mem_iff
#print axioms GL3LLC.CloseFields.Proximity.Entry.difference
assert_no_sorry GL3LLC.CloseFields.Proximity.Entry.difference
#print axioms GL3LLC.CloseFields.Proximity.Entry.unit_coeff
assert_no_sorry GL3LLC.CloseFields.Proximity.Entry.unit_coeff
#print axioms GL3LLC.AutomorphicCubic.large_twist_depth
assert_no_sorry GL3LLC.AutomorphicCubic.large_twist_depth
#print axioms GL3LLC.AutomorphicCubic.large_character_value
assert_no_sorry GL3LLC.AutomorphicCubic.large_character_value
#print axioms GL3LLC.AutomorphicCubic.large_norm_value
assert_no_sorry GL3LLC.AutomorphicCubic.large_norm_value
#print axioms GL3LLC.IwahoriNormalizer.regular_supercuspidal
assert_no_sorry GL3LLC.IwahoriNormalizer.regular_supercuspidal
#print axioms GL3LLC.IwahoriNormalizer.induction_swan
assert_no_sorry GL3LLC.IwahoriNormalizer.induction_swan
#print axioms GL3LLC.AutomorphicCubic.large_twist_value
assert_no_sorry GL3LLC.AutomorphicCubic.large_twist_value
#print axioms GL3LLC.IwahoriNormalizer.exists_intermediate
assert_no_sorry GL3LLC.IwahoriNormalizer.exists_intermediate
#print axioms GL3LLC.IwahoriNormalizer.exists_regular_type
assert_no_sorry GL3LLC.IwahoriNormalizer.exists_regular_type
#print axioms GL3LLC.IwahoriNormalizer.regularInduction_iff
assert_no_sorry GL3LLC.IwahoriNormalizer.regularInduction_iff
#print axioms GL3LLC.IwahoriNormalizer.regularInduction_injective
assert_no_sorry GL3LLC.IwahoriNormalizer.regularInduction_injective
#print axioms GL3LLC.IwahoriNormalizer.regularInduction_fiber
assert_no_sorry GL3LLC.IwahoriNormalizer.regularInduction_fiber
#print axioms GL3LLC.IwahoriNormalizer.regularEquiv
assert_no_sorry GL3LLC.IwahoriNormalizer.regularEquiv
#print axioms GL3LLC.IwahoriNormalizer.regular_dimension
assert_no_sorry GL3LLC.IwahoriNormalizer.regular_dimension
#print axioms GL3LLC.IwahoriNormalizer.regular_card
assert_no_sorry GL3LLC.IwahoriNormalizer.regular_card
#print axioms GL3LLC.IwahoriNormalizer.automorphic_normalized_count
assert_no_sorry GL3LLC.IwahoriNormalizer.automorphic_normalized_count
#print axioms GL3LLC.CubicParameter.type_dim
assert_no_sorry GL3LLC.CubicParameter.type_dim
#print axioms GL3LLC.CubicParameter.type_dim_product
assert_no_sorry GL3LLC.CubicParameter.type_dim_product
#print axioms GL3LLC.RankThree.mixed_normalizedWeil_count
assert_no_sorry GL3LLC.RankThree.mixed_normalizedWeil_count
#print axioms GL3LLC.RankThree.equal_normalizedWeil_count
assert_no_sorry GL3LLC.RankThree.equal_normalizedWeil_count
#print axioms GL3LLC.RankThree.weil_normalized_count
assert_no_sorry GL3LLC.RankThree.weil_normalized_count
#print axioms GL3LLC.RankThree.weil_orbit_count
assert_no_sorry GL3LLC.RankThree.weil_orbit_count
#print axioms GL3LLC.CubicParameter.large_automorphic_at
assert_no_sorry GL3LLC.CubicParameter.large_automorphic_at
#print axioms GL3LLC.CloseFields.Proximity.Layer.mul
assert_no_sorry GL3LLC.CloseFields.Proximity.Layer.mul
#print axioms GL3LLC.CloseFields.Proximity.Layer.lift
assert_no_sorry GL3LLC.CloseFields.Proximity.Layer.lift
#print axioms GL3LLC.CloseFields.Proximity.Layer.mem_iff
assert_no_sorry GL3LLC.CloseFields.Proximity.Layer.mem_iff
#print axioms GL3LLC.CloseFields.Proximity.Layer.trace_phase
assert_no_sorry GL3LLC.CloseFields.Proximity.Layer.trace_phase
#print axioms GL3LLC.CloseFields.Proximity.Layer.det_rel
assert_no_sorry GL3LLC.CloseFields.Proximity.Layer.det_rel
#print axioms GL3LLC.CloseFields.Proximity.Paired.total
assert_no_sorry GL3LLC.CloseFields.Proximity.Paired.total
#print axioms GL3LLC.CloseFields.Proximity.Paired.mul
assert_no_sorry GL3LLC.CloseFields.Proximity.Paired.mul
#print axioms GL3LLC.CloseFields.Proximity.Paired.mem_U_iff
assert_no_sorry GL3LLC.CloseFields.Proximity.Paired.mem_U_iff
#print axioms GL3LLC.CloseFields.Proximity.orderEquiv_apply
assert_no_sorry GL3LLC.CloseFields.Proximity.orderEquiv_apply
#print axioms GL3LLC.CloseFields.Proximity.normalizerEquiv_apply
assert_no_sorry GL3LLC.CloseFields.Proximity.normalizerEquiv_apply
#print axioms GL3LLC.CloseFields.Proximity.paired_scalar
assert_no_sorry GL3LLC.CloseFields.Proximity.paired_scalar
#print axioms GL3LLC.CloseFields.Proximity.paired_shift
assert_no_sorry GL3LLC.CloseFields.Proximity.paired_shift
#print axioms GL3LLC.CloseFields.Proximity.barEquiv_apply
assert_no_sorry GL3LLC.CloseFields.Proximity.barEquiv_apply
#print axioms GL3LLC.CloseFields.Proximity.lastEquiv_apply
assert_no_sorry GL3LLC.CloseFields.Proximity.lastEquiv_apply
#print axioms GL3LLC.CloseFields.Proximity.digit_transport
assert_no_sorry GL3LLC.CloseFields.Proximity.digit_transport
#print axioms GL3LLC.CloseFields.Proximity.gradedChar_transport
assert_no_sorry GL3LLC.CloseFields.Proximity.gradedChar_transport
#print axioms GL3LLC.CloseFields.Proximity.regular_iff
assert_no_sorry GL3LLC.CloseFields.Proximity.regular_iff
#print axioms GL3LLC.CloseFields.Proximity.regularClassEquiv_cls
assert_no_sorry GL3LLC.CloseFields.Proximity.regularClassEquiv_cls
#print axioms GL3LLC.CloseFields.Proximity.paired_scalarAt
assert_no_sorry GL3LLC.CloseFields.Proximity.paired_scalarAt
#print axioms GL3LLC.CloseFields.Proximity.paired_action
assert_no_sorry GL3LLC.CloseFields.Proximity.paired_action
#print axioms GL3LLC.CloseFields.Proximity.exists_cosets
assert_no_sorry GL3LLC.CloseFields.Proximity.exists_cosets
#print axioms GL3LLC.CloseFields.Proximity.induction_traceTerm
assert_no_sorry GL3LLC.CloseFields.Proximity.induction_traceTerm
#print axioms GL3LLC.CloseFields.sharp_bounds
assert_no_sorry GL3LLC.CloseFields.sharp_bounds
#print axioms GL3LLC.CloseFields.GroupRelation.mapEquiv
assert_no_sorry GL3LLC.CloseFields.GroupRelation.mapEquiv
#print axioms GL3LLC.CloseFields.GroupRelation.quotEquiv
assert_no_sorry GL3LLC.CloseFields.GroupRelation.quotEquiv
#print axioms GL3LLC.FiniteIrreducible.push_apply
assert_no_sorry GL3LLC.FiniteIrreducible.push_apply
#print axioms GL3LLC.FiniteIrreducible.regular_push_iff
assert_no_sorry GL3LLC.FiniteIrreducible.regular_push_iff
#print axioms GL3LLC.FiniteIrreducible.regularEquiv
assert_no_sorry GL3LLC.FiniteIrreducible.regularEquiv
#print axioms GL3LLC.IwahoriInduction.traceTerm_congr
assert_no_sorry GL3LLC.IwahoriInduction.traceTerm_congr
#print axioms GL3LLC.IwahoriInduction.det_trivial
assert_no_sorry GL3LLC.IwahoriInduction.det_trivial
#print axioms GL3LLC.IwahoriInduction.shell_dual
assert_no_sorry GL3LLC.IwahoriInduction.shell_dual
#print axioms GL3LLC.IwahoriInduction.fourier_shift
assert_no_sorry GL3LLC.IwahoriInduction.fourier_shift
#print axioms GL3LLC.IwahoriInduction.fixed_dual
assert_no_sorry GL3LLC.IwahoriInduction.fixed_dual
#print axioms GL3LLC.IwahoriInduction.matrixCoeff_isCoefficient
assert_no_sorry GL3LLC.IwahoriInduction.matrixCoeff_isCoefficient
#print axioms GL3LLC.VectorInduction.twist_equiv
assert_no_sorry GL3LLC.VectorInduction.twist_equiv
#print axioms GL3LLC.VectorInduction.twist_induced
assert_no_sorry GL3LLC.VectorInduction.twist_induced
#print axioms GL3LLC.VectorInduction.twistType_irreducible
assert_no_sorry GL3LLC.VectorInduction.twistType_irreducible
#print axioms GL3LLC.WittDifferential.D_add
assert_no_sorry GL3LLC.WittDifferential.D_add
#print axioms GL3LLC.WittDifferential.truncatedD_apply
assert_no_sorry GL3LLC.WittDifferential.truncatedD_apply
#print axioms GL3LLC.WittDifferential.truncatedD_add
assert_no_sorry GL3LLC.WittDifferential.truncatedD_add
#print axioms GL3LLC.WittDifferential.ghost_differential
assert_no_sorry GL3LLC.WittDifferential.ghost_differential
#print axioms GL3LLC.Fourier.laurentPsi_exp
assert_no_sorry GL3LLC.Fourier.laurentPsi_exp
#print axioms GL3LLC.Fourier.laurentPsi_normalized
assert_no_sorry GL3LLC.Fourier.laurentPsi_normalized
#print axioms GL3LLC.Fourier.laurentPsi_teichmuller
assert_no_sorry GL3LLC.Fourier.laurentPsi_teichmuller
#print axioms GL3LLC.Fourier.laurentPsi_conductor
assert_no_sorry GL3LLC.Fourier.laurentPsi_conductor
#print axioms GL3LLC.Fourier.laurent_mem_lattice_iff
assert_no_sorry GL3LLC.Fourier.laurent_mem_lattice_iff
#print axioms GL3LLC.Fourier.principalPower
assert_no_sorry GL3LLC.Fourier.principalPower
#print axioms GL3LLC.Fourier.r_coprime
assert_no_sorry GL3LLC.Fourier.r_coprime
#print axioms GL3LLC.Fourier.r_prime_to_three
assert_no_sorry GL3LLC.Fourier.r_prime_to_three
#print axioms GL3LLC.Fourier.exists_tame_uniformizer
assert_no_sorry GL3LLC.Fourier.exists_tame_uniformizer
#print axioms GL3LLC.Fourier.exists_uniformizer
assert_no_sorry GL3LLC.Fourier.exists_uniformizer
#print axioms GL3LLC.CloseFields.Proximity.paired_twisted_action
assert_no_sorry GL3LLC.CloseFields.Proximity.paired_twisted_action
#print axioms GL3LLC.CloseFields.Proximity.normalizedInductionEquiv
assert_no_sorry GL3LLC.CloseFields.Proximity.normalizedInductionEquiv
#print axioms GL3LLC.CloseFields.Proximity.realize_normalized
assert_no_sorry GL3LLC.CloseFields.Proximity.realize_normalized
#print axioms GL3LLC.CloseFields.Proximity.twisted_inducing_type
assert_no_sorry GL3LLC.CloseFields.Proximity.twisted_inducing_type
#print axioms GL3LLC.CloseFields.Proximity.twisted_type_transfer
assert_no_sorry GL3LLC.CloseFields.Proximity.twisted_type_transfer
#print axioms GL3LLC.CloseFields.Proximity.induction_central
assert_no_sorry GL3LLC.CloseFields.Proximity.induction_central
#print axioms GL3LLC.CloseFields.Proximity.induction_epsilon
assert_no_sorry GL3LLC.CloseFields.Proximity.induction_epsilon
#print axioms GL3LLC.IwahoriInduction.central_trace
assert_no_sorry GL3LLC.IwahoriInduction.central_trace
#print axioms GL3LLC.IwahoriInduction.central_trace_quotient
assert_no_sorry GL3LLC.IwahoriInduction.central_trace_quotient
#print axioms GL3LLC.IwahoriInduction.central_coeff
assert_no_sorry GL3LLC.IwahoriInduction.central_coeff
#print axioms GL3LLC.CloseFields.Proximity.compactAuto_factors
assert_no_sorry GL3LLC.CloseFields.Proximity.compactAuto_factors
#print axioms GL3LLC.CloseFields.Proximity.normalized_factors
assert_no_sorry GL3LLC.CloseFields.Proximity.normalized_factors
#print axioms GL3LLC.CloseFields.Proximity.normalized_transport
assert_no_sorry GL3LLC.CloseFields.Proximity.normalized_transport
#print axioms GL3LLC.CloseFields.Proximity.finite_automorphic_transport
assert_no_sorry GL3LLC.CloseFields.Proximity.finite_automorphic_transport
#print axioms GL3LLC.CloseFields.Proximity.finite_type_transport
assert_no_sorry GL3LLC.CloseFields.Proximity.finite_type_transport
#print axioms GL3LLC.CloseFields.Proximity.unnormalize
assert_no_sorry GL3LLC.CloseFields.Proximity.unnormalize
#print axioms GL3LLC.RankThree.AutoClass.large_twist_eps
assert_no_sorry GL3LLC.RankThree.AutoClass.large_twist_eps
#print axioms GL3LLC.RankThree.AutoClass.prime_twist_swan
assert_no_sorry GL3LLC.RankThree.AutoClass.prime_twist_swan
#print axioms GL3LLC.RankThree.AutoClass.prime_normalize
assert_no_sorry GL3LLC.RankThree.AutoClass.prime_normalize
#print axioms GL3LLC.RankThree.AutoClass.prime_swan_unramified
assert_no_sorry GL3LLC.RankThree.AutoClass.prime_swan_unramified
#print axioms GL3LLC.CloseFields.Proximity.exists_transport
assert_no_sorry GL3LLC.CloseFields.Proximity.exists_transport
#print axioms GL3LLC.CloseFields.Proximity.match_of_transfer
assert_no_sorry GL3LLC.CloseFields.Proximity.match_of_transfer
#print axioms GL3LLC.CloseFields.Proximity.inverse_match
assert_no_sorry GL3LLC.CloseFields.Proximity.inverse_match
#print axioms GL3LLC.RankThree.large_twist_match
assert_no_sorry GL3LLC.RankThree.large_twist_match
#print axioms GL3LLC.CloseFields.Proximity.transported_match
assert_no_sorry GL3LLC.CloseFields.Proximity.transported_match
#print axioms GL3LLC.CloseFields.sharpProximity
assert_no_sorry GL3LLC.CloseFields.sharpProximity
#print axioms GL3LLC.CloseFields.small_conductor_comparison
assert_no_sorry GL3LLC.CloseFields.small_conductor_comparison
#print axioms GL3LLC.IwahoriInduction.shell_primal
assert_no_sorry GL3LLC.IwahoriInduction.shell_primal
#print axioms GL3LLC.IwahoriInduction.shallow_integral
assert_no_sorry GL3LLC.IwahoriInduction.shallow_integral
#print axioms GL3LLC.RankThree.AutoClass.prime_scalar
assert_no_sorry GL3LLC.RankThree.AutoClass.prime_scalar
#print axioms GL3LLC.RankThree.WeilClass.large_twist_eps
assert_no_sorry GL3LLC.RankThree.WeilClass.large_twist_eps
#print axioms GL3LLC.WittPolar.D_add
assert_no_sorry GL3LLC.WittPolar.D_add
#print axioms GL3LLC.WittPolar.D_eq_sum
assert_no_sorry GL3LLC.WittPolar.D_eq_sum
#print axioms GL3LLC.WittPolar.D_coeff_zero
assert_no_sorry GL3LLC.WittPolar.D_coeff_zero
#print axioms GL3LLC.WittPolar.fil_iff_weight_le
assert_no_sorry GL3LLC.WittPolar.fil_iff_weight_le
#print axioms GL3LLC.WittPolar.unique_highest
assert_no_sorry GL3LLC.WittPolar.unique_highest
#print axioms GL3LLC.WittPolar.D_ne_zero
assert_no_sorry GL3LLC.WittPolar.D_ne_zero
#print axioms GL3LLC.WittPolar.order_D
assert_no_sorry GL3LLC.WittPolar.order_D
#print axioms GL3LLC.WittPolar.D_leading
assert_no_sorry GL3LLC.WittPolar.D_leading
#print axioms GL3LLC.WittPolar.sum_leading_ne_zero
assert_no_sorry GL3LLC.WittPolar.sum_leading_ne_zero
#print axioms GL3LLC.WittPolar.order_sum
assert_no_sorry GL3LLC.WittPolar.order_sum
#print axioms GL3LLC.WittPolar.truncate_verschiebung
assert_no_sorry GL3LLC.WittPolar.truncate_verschiebung
#print axioms GL3LLC.WittPolar.add_last_coeff
assert_no_sorry GL3LLC.WittPolar.add_last_coeff
#print axioms GL3LLC.WittPolar.D_last
assert_no_sorry GL3LLC.WittPolar.D_last
#print axioms GL3LLC.WittPolar.last_add
assert_no_sorry GL3LLC.WittPolar.last_add
#print axioms GL3LLC.WittPolar.D_add_last
assert_no_sorry GL3LLC.WittPolar.D_add_last
#print axioms GL3LLC.WittPolar.D_critical_coeff
assert_no_sorry GL3LLC.WittPolar.D_critical_coeff
#print axioms GL3LLC.WittPolar.residual
assert_no_sorry GL3LLC.WittPolar.residual
#print axioms GL3LLC.WittPolar.residual_weight_lt
assert_no_sorry GL3LLC.WittPolar.residual_weight_lt
#print axioms GL3LLC.WittPolar.order_critical
assert_no_sorry GL3LLC.WittPolar.order_critical
#print axioms GL3LLC.WittPolar.standard_card
assert_no_sorry GL3LLC.WittPolar.standard_card
#print axioms GL3LLC.WittPolar.standardEquiv
assert_no_sorry GL3LLC.WittPolar.standardEquiv
#print axioms GL3LLC.WittPolar.covers_principal
assert_no_sorry GL3LLC.WittPolar.covers_principal
#print axioms GL3LLC.WittPolar.mapW_truncate
assert_no_sorry GL3LLC.WittPolar.mapW_truncate
#print axioms GL3LLC.WittPolar.polar_ghost
assert_no_sorry GL3LLC.WittPolar.polar_ghost
#print axioms GL3LLC.WittPolar.exp_argument
assert_no_sorry GL3LLC.WittPolar.exp_argument
#print axioms GL3LLC.WittPolar.critical_cases
assert_no_sorry GL3LLC.WittPolar.critical_cases
#print axioms GL3LLC.WittPolar.D_criticalT
assert_no_sorry GL3LLC.WittPolar.D_criticalT
#print axioms GL3LLC.WittPolar.critical_close
assert_no_sorry GL3LLC.WittPolar.critical_close
#print axioms GL3LLC.WittPolar.UnitRule.exponential
assert_no_sorry GL3LLC.WittPolar.UnitRule.exponential
#print axioms GL3LLC.WittPolar.UnitRule.trivial
assert_no_sorry GL3LLC.WittPolar.UnitRule.trivial
#print axioms GL3LLC.WittPolar.extend_add
assert_no_sorry GL3LLC.WittPolar.extend_add
#print axioms GL3LLC.WittPolar.extend_last
assert_no_sorry GL3LLC.WittPolar.extend_last
#print axioms GL3LLC.WittPolar.standard_extend_iff
assert_no_sorry GL3LLC.WittPolar.standard_extend_iff
#print axioms GL3LLC.WittPolar.weight_extend
assert_no_sorry GL3LLC.WittPolar.weight_extend
#print axioms GL3LLC.WittPolar.fil_extend_iff
assert_no_sorry GL3LLC.WittPolar.fil_extend_iff
#print axioms GL3LLC.WittPolar.D_extend
assert_no_sorry GL3LLC.WittPolar.D_extend
#print axioms GL3LLC.WittLift.derivative_mul
assert_no_sorry GL3LLC.WittLift.derivative_mul
#print axioms GL3LLC.WittLift.deriv_residue_zero
assert_no_sorry GL3LLC.WittLift.deriv_residue_zero
#print axioms GL3LLC.WittLift.map_derivative
assert_no_sorry GL3LLC.WittLift.map_derivative
#print axioms GL3LLC.WittLift.red_derivation
assert_no_sorry GL3LLC.WittLift.red_derivation
#print axioms GL3LLC.WittLift.red_lift
assert_no_sorry GL3LLC.WittLift.red_lift
#print axioms GL3LLC.WittLift.exists_inverse
assert_no_sorry GL3LLC.WittLift.exists_inverse
#print axioms GL3LLC.WittLift.exists_unit_lift
assert_no_sorry GL3LLC.WittLift.exists_unit_lift
#print axioms GL3LLC.WittLift.lift_order
assert_no_sorry GL3LLC.WittLift.lift_order
#print axioms GL3LLC.WittLift.ghost_deriv
assert_no_sorry GL3LLC.WittLift.ghost_deriv
#print axioms GL3LLC.WittLift.ghost_from
assert_no_sorry GL3LLC.WittLift.ghost_from
#print axioms GL3LLC.WittLift.residue_exp2
assert_no_sorry GL3LLC.WittLift.residue_exp2
#print axioms GL3LLC.Fourier.asChar_exp
assert_no_sorry GL3LLC.Fourier.asChar_exp
#print axioms GL3LLC.Fourier.asChar_neg
assert_no_sorry GL3LLC.Fourier.asChar_neg
#print axioms GL3LLC.Fourier.asChar_add
assert_no_sorry GL3LLC.Fourier.asChar_add
#print axioms GL3LLC.Fourier.asChar_cube
assert_no_sorry GL3LLC.Fourier.asChar_cube
#print axioms GL3LLC.Fourier.asChar_unit
assert_no_sorry GL3LLC.Fourier.asChar_unit
#print axioms GL3LLC.Fourier.asChar_unit_exp
assert_no_sorry GL3LLC.Fourier.asChar_unit_exp
#print axioms GL3LLC.Fourier.asChar_conductor
assert_no_sorry GL3LLC.Fourier.asChar_conductor
#print axioms GL3LLC.Fourier.asChar_conductor_le
assert_no_sorry GL3LLC.Fourier.asChar_conductor_le
#print axioms GL3LLC.Fourier.adapted_trivial
assert_no_sorry GL3LLC.Fourier.adapted_trivial
#print axioms GL3LLC.Fourier.adapted_conductor_le
assert_no_sorry GL3LLC.Fourier.adapted_conductor_le
#print axioms GL3LLC.Fourier.square_tame
assert_no_sorry GL3LLC.Fourier.square_tame
#print axioms GL3LLC.Fourier.product_conductor
assert_no_sorry GL3LLC.Fourier.product_conductor
#print axioms GL3LLC.CubicParameter.agrees_trivial
assert_no_sorry GL3LLC.CubicParameter.agrees_trivial
#print axioms GL3LLC.CubicParameter.model_trivial
assert_no_sorry GL3LLC.CubicParameter.model_trivial
#print axioms GL3LLC.CubicParameter.model_conductor_le
assert_no_sorry GL3LLC.CubicParameter.model_conductor_le
#print axioms GL3LLC.CubicParameter.fourier_conductor
assert_no_sorry GL3LLC.CubicParameter.fourier_conductor
#print axioms GL3LLC.LaurentEmbedding.embed_X
assert_no_sorry GL3LLC.LaurentEmbedding.embed_X
#print axioms GL3LLC.LaurentEmbedding.embed_order
assert_no_sorry GL3LLC.LaurentEmbedding.embed_order
#print axioms GL3LLC.LaurentEmbedding.embed_leading
assert_no_sorry GL3LLC.LaurentEmbedding.embed_leading
#print axioms GL3LLC.LaurentEmbedding.embed_coeff
assert_no_sorry GL3LLC.LaurentEmbedding.embed_coeff
#print axioms GL3LLC.LaurentEmbedding.embed_close
assert_no_sorry GL3LLC.LaurentEmbedding.embed_close
#print axioms GL3LLC.LaurentEmbedding.embed_taylor
assert_no_sorry GL3LLC.LaurentEmbedding.embed_taylor
#print axioms GL3LLC.WittPolar.RingFil.add
assert_no_sorry GL3LLC.WittPolar.RingFil.add
#print axioms GL3LLC.WittPolar.RingFil.neg
assert_no_sorry GL3LLC.WittPolar.RingFil.neg
#print axioms GL3LLC.WittPolar.RingFil.map
assert_no_sorry GL3LLC.WittPolar.RingFil.map
#print axioms GL3LLC.WittPolar.ringFil_map_iff
assert_no_sorry GL3LLC.WittPolar.ringFil_map_iff
#print axioms GL3LLC.WittPolar.Fil.add
assert_no_sorry GL3LLC.WittPolar.Fil.add
#print axioms GL3LLC.WittPolar.Fil.neg
assert_no_sorry GL3LLC.WittPolar.Fil.neg
#print axioms GL3LLC.WittPolar.Fil.map
assert_no_sorry GL3LLC.WittPolar.Fil.map
#print axioms GL3LLC.WittPolar.truncate_teichmuller_mul_coeff
assert_no_sorry GL3LLC.WittPolar.truncate_teichmuller_mul_coeff
#print axioms GL3LLC.WittPolar.relativeD_map
assert_no_sorry GL3LLC.WittPolar.relativeD_map
#print axioms GL3LLC.WittPolar.relativeD_eq_D
assert_no_sorry GL3LLC.WittPolar.relativeD_eq_D
#print axioms GL3LLC.WittPolar.relativeD_add
assert_no_sorry GL3LLC.WittPolar.relativeD_add
#print axioms GL3LLC.WittPolar.spike_eq_verschiebung
assert_no_sorry GL3LLC.WittPolar.spike_eq_verschiebung
#print axioms GL3LLC.WittPolar.spike_map
assert_no_sorry GL3LLC.WittPolar.spike_map
#print axioms GL3LLC.WittPolar.spike_fil
assert_no_sorry GL3LLC.WittPolar.spike_fil
#print axioms GL3LLC.WittPolar.relativeD_spike
assert_no_sorry GL3LLC.WittPolar.relativeD_spike
#print axioms GL3LLC.WittPolar.relativeD_add_spike
assert_no_sorry GL3LLC.WittPolar.relativeD_add_spike
#print axioms GL3LLC.WittPolar.character_spec
assert_no_sorry GL3LLC.WittPolar.character_spec
#print axioms GL3LLC.WittPolar.ExpEvaluation.trivial
assert_no_sorry GL3LLC.WittPolar.ExpEvaluation.trivial
#print axioms GL3LLC.WittPolar.unit_log
assert_no_sorry GL3LLC.WittPolar.unit_log
#print axioms GL3LLC.WittPolar.tame_unit_log
assert_no_sorry GL3LLC.WittPolar.tame_unit_log
#print axioms GL3LLC.WittPolar.tame_unit_exp
assert_no_sorry GL3LLC.WittPolar.tame_unit_exp
#print axioms GL3LLC.WittPolar.tame_conductor_eq
assert_no_sorry GL3LLC.WittPolar.tame_conductor_eq
#print axioms GL3LLC.WittPolar.IsCharacter.unique
assert_no_sorry GL3LLC.WittPolar.IsCharacter.unique
#print axioms GL3LLC.WittPolar.character_truncate
assert_no_sorry GL3LLC.WittPolar.character_truncate
#print axioms GL3LLC.WittPolar.character_add
assert_no_sorry GL3LLC.WittPolar.character_add
#print axioms GL3LLC.WittPolar.character_sub
assert_no_sorry GL3LLC.WittPolar.character_sub
#print axioms GL3LLC.WittPolar.character_add_coboundary
assert_no_sorry GL3LLC.WittPolar.character_add_coboundary
#print axioms GL3LLC.WittPolar.character_extend
assert_no_sorry GL3LLC.WittPolar.character_extend
#print axioms GL3LLC.WittPolar.character_last
assert_no_sorry GL3LLC.WittPolar.character_last
#print axioms GL3LLC.WittPolar.character_exp2
assert_no_sorry GL3LLC.WittPolar.character_exp2
#print axioms GL3LLC.WittPolar.character_monomial
assert_no_sorry GL3LLC.WittPolar.character_monomial
#print axioms GL3LLC.WittPolar.character_uniformizer
assert_no_sorry GL3LLC.WittPolar.character_uniformizer
#print axioms GL3LLC.WittPolar.character_constant
assert_no_sorry GL3LLC.WittPolar.character_constant
#print axioms GL3LLC.WittPolar.character_tame_part
assert_no_sorry GL3LLC.WittPolar.character_tame_part
#print axioms GL3LLC.WittPolar.Fil.exp_evaluation
assert_no_sorry GL3LLC.WittPolar.Fil.exp_evaluation
#print axioms GL3LLC.WittPolar.Represents.exact
assert_no_sorry GL3LLC.WittPolar.Represents.exact
#print axioms GL3LLC.WittPolar.Represents.weight_eq
assert_no_sorry GL3LLC.WittPolar.Represents.weight_eq
#print axioms GL3LLC.WittPolar.quadratic_unit
assert_no_sorry GL3LLC.WittPolar.quadratic_unit
#print axioms GL3LLC.WittPolar.differential_estimate
assert_no_sorry GL3LLC.WittPolar.differential_estimate
#print axioms GL3LLC.WittPolar.critical_estimate
assert_no_sorry GL3LLC.WittPolar.critical_estimate
#print axioms GL3LLC.WittPolar.Represents.unitRule
assert_no_sorry GL3LLC.WittPolar.Represents.unitRule
#print axioms GL3LLC.WittPolar.standard_separates
assert_no_sorry GL3LLC.WittPolar.standard_separates
#print axioms GL3LLC.WittPolar.standard_representative
assert_no_sorry GL3LLC.WittPolar.standard_representative
#print axioms GL3LLC.WittPolar.polar_decomposition
assert_no_sorry GL3LLC.WittPolar.polar_decomposition
#print axioms GL3LLC.WittPolar.critical_residual
assert_no_sorry GL3LLC.WittPolar.critical_residual
#print axioms GL3LLC.WittPolar.critical_normalization
assert_no_sorry GL3LLC.WittPolar.critical_normalization
#print axioms GL3LLC.Fourier.gamma_standard
assert_no_sorry GL3LLC.Fourier.gamma_standard
#print axioms GL3LLC.Fourier.represents_recover
assert_no_sorry GL3LLC.Fourier.represents_recover
#print axioms GL3LLC.Fourier.kummer_eq
assert_no_sorry GL3LLC.Fourier.kummer_eq
#print axioms GL3LLC.Fourier.kummer_sq
assert_no_sorry GL3LLC.Fourier.kummer_sq
#print axioms GL3LLC.Fourier.kummer_tame
assert_no_sorry GL3LLC.Fourier.kummer_tame
#print axioms GL3LLC.Fourier.gamma_recover
assert_no_sorry GL3LLC.Fourier.gamma_recover
#print axioms GL3LLC.Fourier.recover_change
assert_no_sorry GL3LLC.Fourier.recover_change
#print axioms GL3LLC.Fourier.gamma_conductor
assert_no_sorry GL3LLC.Fourier.gamma_conductor
#print axioms GL3LLC.Fourier.gamma_swan
assert_no_sorry GL3LLC.Fourier.gamma_swan
#print axioms GL3LLC.LaurentEmbedding.existsUnique_expansion
assert_no_sorry GL3LLC.LaurentEmbedding.existsUnique_expansion
#print axioms GL3LLC.LaurentEmbedding.expansion_orderTop_iff
assert_no_sorry GL3LLC.LaurentEmbedding.expansion_orderTop_iff
#print axioms GL3LLC.LaurentEmbedding.basis_apply
assert_no_sorry GL3LLC.LaurentEmbedding.basis_apply
#print axioms GL3LLC.LaurentEmbedding.basis_repr
assert_no_sorry GL3LLC.LaurentEmbedding.basis_repr
#print axioms GL3LLC.LaurentEmbedding.finrank
assert_no_sorry GL3LLC.LaurentEmbedding.finrank
#print axioms GL3LLC.LaurentEmbedding.derivative_embed
assert_no_sorry GL3LLC.LaurentEmbedding.derivative_embed
#print axioms GL3LLC.LaurentEmbedding.different_eq
assert_no_sorry GL3LLC.LaurentEmbedding.different_eq
#print axioms GL3LLC.LaurentEmbedding.different_orderTop
assert_no_sorry GL3LLC.LaurentEmbedding.different_orderTop
#print axioms GL3LLC.LaurentEmbedding.isSeparable_iff
assert_no_sorry GL3LLC.LaurentEmbedding.isSeparable_iff
#print axioms GL3LLC.LaurentEmbedding.frame_realizes
assert_no_sorry GL3LLC.LaurentEmbedding.frame_realizes
#print axioms GL3LLC.LaurentEmbedding.Frame.hasTrace
assert_no_sorry GL3LLC.LaurentEmbedding.Frame.hasTrace
#print axioms GL3LLC.LaurentEmbedding.Frame.connection_residue
assert_no_sorry GL3LLC.LaurentEmbedding.Frame.connection_residue
#print axioms GL3LLC.LaurentEmbedding.Extension.degree
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.degree
#print axioms GL3LLC.LaurentEmbedding.Extension.ramification
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.ramification
#print axioms GL3LLC.LaurentEmbedding.Extension.residue
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.residue
#print axioms GL3LLC.LaurentEmbedding.Extension.different_order
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.different_order
#print axioms GL3LLC.LaurentEmbedding.Extension.separable_iff
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.separable_iff
#print axioms GL3LLC.LaurentEmbedding.Extension.purelyInseparable_iff
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.purelyInseparable_iff
#print axioms GL3LLC.LaurentEmbedding.Extension.tame_monomial
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.tame_monomial
#print axioms GL3LLC.LaurentEmbedding.Extension.tame_degree
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.tame_degree
#print axioms GL3LLC.LaurentEmbedding.Extension.tame_ramification
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.tame_ramification
#print axioms GL3LLC.LaurentEmbedding.Extension.tame_residue
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.tame_residue
#print axioms GL3LLC.LaurentEmbedding.Extension.tame_separable
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.tame_separable
#print axioms GL3LLC.LaurentEmbedding.Extension.tame_different
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.tame_different
#print axioms GL3LLC.LaurentEmbedding.Extension.cubicBasis_repr
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.cubicBasis_repr
#print axioms GL3LLC.LaurentEmbedding.Extension.matrix_apply
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.matrix_apply
#print axioms GL3LLC.LaurentEmbedding.Extension.connection_residue
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.connection_residue
#print axioms GL3LLC.LaurentEmbedding.Extension.trace_residue
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.trace_residue
#print axioms GL3LLC.LaurentEmbedding.Extension.trace_phase
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.trace_phase
#print axioms GL3LLC.LaurentEmbedding.Extension.connection_phase
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.connection_phase
#print axioms GL3LLC.LaurentEmbedding.Extension.matrix_taylor
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.matrix_taylor
#print axioms GL3LLC.LaurentEmbedding.Extension.matrix_ratio
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.matrix_ratio
#print axioms GL3LLC.LaurentEmbedding.Extension.matrix_beta
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.matrix_beta
#print axioms GL3LLC.LaurentEmbedding.Extension.matrix_ratio_taylor
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.matrix_ratio_taylor
#print axioms GL3LLC.LaurentEmbedding.Extension.asChar_shift
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.asChar_shift
#print axioms GL3LLC.LaurentEmbedding.Extension.near_phase
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.near_phase
#print axioms GL3LLC.LaurentEmbedding.Extension.unitRule_iff
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.unitRule_iff
#print axioms GL3LLC.LaurentEmbedding.Extension.unitRule_of_adapted_at
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.unitRule_of_adapted_at
#print axioms GL3LLC.LaurentEmbedding.Extension.exists_adapted_iff_unitRule
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.exists_adapted_iff_unitRule
#print axioms GL3LLC.LaurentEmbedding.Extension.adapted_change
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.adapted_change
#print axioms GL3LLC.WittPolar.deformed_identity
assert_no_sorry GL3LLC.WittPolar.deformed_identity
#print axioms GL3LLC.WittPolar.deformed_fil
assert_no_sorry GL3LLC.WittPolar.deformed_fil
#print axioms GL3LLC.WittPolar.deformed_residual_fil
assert_no_sorry GL3LLC.WittPolar.deformed_residual_fil
#print axioms GL3LLC.WittPolar.relativeD_ringLast
assert_no_sorry GL3LLC.WittPolar.relativeD_ringLast
#print axioms GL3LLC.WittPolar.familyBeta_isUnit
assert_no_sorry GL3LLC.WittPolar.familyBeta_isUnit
#print axioms GL3LLC.WittPolar.familyT_mul
assert_no_sorry GL3LLC.WittPolar.familyT_mul
#print axioms GL3LLC.WittPolar.familyL_open
assert_no_sorry GL3LLC.WittPolar.familyL_open
#print axioms GL3LLC.WittPolar.familyT_derivative_ord
assert_no_sorry GL3LLC.WittPolar.familyT_derivative_ord
#print axioms GL3LLC.WittPolar.deformed_specialization
assert_no_sorry GL3LLC.WittPolar.deformed_specialization
#print axioms GL3LLC.WittPolar.deformed_zero_fiber
assert_no_sorry GL3LLC.WittPolar.deformed_zero_fiber
#print axioms GL3LLC.WittPolar.deformedL_open
assert_no_sorry GL3LLC.WittPolar.deformedL_open
#print axioms GL3LLC.WittPolar.deformation_exponents
assert_no_sorry GL3LLC.WittPolar.deformation_exponents
#print axioms GL3LLC.TateTrace.HasTrace.unique
assert_no_sorry GL3LLC.TateTrace.HasTrace.unique
#print axioms GL3LLC.TateTrace.HasTrace.commutator
assert_no_sorry GL3LLC.TateTrace.HasTrace.commutator
#print axioms GL3LLC.TateTrace.HasTrace.sandwich
assert_no_sorry GL3LLC.TateTrace.HasTrace.sandwich
#print axioms GL3LLC.TateTrace.HasTrace.sandwich_zero
assert_no_sorry GL3LLC.TateTrace.HasTrace.sandwich_zero
#print axioms GL3LLC.TateTrace.HasTrace.cyclic
assert_no_sorry GL3LLC.TateTrace.HasTrace.cyclic
#print axioms GL3LLC.LaurentBoundary.negative_eq_sum
assert_no_sorry GL3LLC.LaurentBoundary.negative_eq_sum
#print axioms GL3LLC.LaurentBoundary.boundary_sub
assert_no_sorry GL3LLC.LaurentBoundary.boundary_sub
#print axioms GL3LLC.LaurentBoundary.block_trace
assert_no_sorry GL3LLC.LaurentBoundary.block_trace
#print axioms GL3LLC.LaurentBoundary.bracket_change
assert_no_sorry GL3LLC.LaurentBoundary.bracket_change
#print axioms GL3LLC.AutomorphicCubic.near_plane_eq
assert_no_sorry GL3LLC.AutomorphicCubic.near_plane_eq
#print axioms GL3LLC.AutomorphicCubic.adapted_transfer
assert_no_sorry GL3LLC.AutomorphicCubic.adapted_transfer
#print axioms GL3LLC.Fourier.norm_obstruction
assert_no_sorry GL3LLC.Fourier.norm_obstruction
#print axioms GL3LLC.Fourier.ramification_dvd_swan
assert_no_sorry GL3LLC.Fourier.ramification_dvd_swan
#print axioms GL3LLC.Fourier.total_intermediate
assert_no_sorry GL3LLC.Fourier.total_intermediate
#print axioms GL3LLC.Fourier.tame_trace_conductor
assert_no_sorry GL3LLC.Fourier.tame_trace_conductor
#print axioms GL3LLC.Fourier.admissible_of_coprime
assert_no_sorry GL3LLC.Fourier.admissible_of_coprime
#print axioms GL3LLC.LaurentEmbedding.Extension.adapted_of_unitRule
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.adapted_of_unitRule
#print axioms GL3LLC.LaurentEmbedding.Extension.critical_adapted
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.critical_adapted
#print axioms GL3LLC.WittPolar.deformed_characters
assert_no_sorry GL3LLC.WittPolar.deformed_characters
#print axioms GL3LLC.WittPolar.deformed_characters_zero
assert_no_sorry GL3LLC.WittPolar.deformed_characters_zero
#print axioms GL3LLC.Fourier.induced_no_fixed
assert_no_sorry GL3LLC.Fourier.induced_no_fixed
#print axioms GL3LLC.Fourier.tame_induction
assert_no_sorry GL3LLC.Fourier.tame_induction
#print axioms GL3LLC.Fourier.gaussian_eq_G
assert_no_sorry GL3LLC.Fourier.gaussian_eq_G
#print axioms GL3LLC.Fourier.gaussian_sq
assert_no_sorry GL3LLC.Fourier.gaussian_sq
#print axioms GL3LLC.Fourier.gaussian_fourth
assert_no_sorry GL3LLC.Fourier.gaussian_fourth
#print axioms GL3LLC.Fourier.gaussian_norm
assert_no_sorry GL3LLC.Fourier.gaussian_norm
#print axioms GL3LLC.Fourier.simple_of_subobjects
assert_no_sorry GL3LLC.Fourier.simple_of_subobjects
#print axioms GL3LLC.Fourier.smooth_of_monodromy
assert_no_sorry GL3LLC.Fourier.smooth_of_monodromy
#print axioms GL3LLC.Fourier.unramified_norm
assert_no_sorry GL3LLC.Fourier.unramified_norm
#print axioms GL3LLC.Fourier.legendre
assert_no_sorry GL3LLC.Fourier.legendre
#print axioms GL3LLC.Fourier.legendre_square
assert_no_sorry GL3LLC.Fourier.legendre_square
#print axioms GL3LLC.Fourier.rational_monomial
assert_no_sorry GL3LLC.Fourier.rational_monomial
#print axioms GL3LLC.Fourier.rational_critical
assert_no_sorry GL3LLC.Fourier.rational_critical
#print axioms GL3LLC.Fourier.rational_deformedT
assert_no_sorry GL3LLC.Fourier.rational_deformedT
#print axioms GL3LLC.Fourier.parameterUnit_ord
assert_no_sorry GL3LLC.Fourier.parameterUnit_ord
#print axioms GL3LLC.Fourier.psiDt_apply
assert_no_sorry GL3LLC.Fourier.psiDt_apply
#print axioms GL3LLC.Fourier.psiDt_conductor
assert_no_sorry GL3LLC.Fourier.psiDt_conductor
#print axioms GL3LLC.Fourier.gammaDt_coe
assert_no_sorry GL3LLC.Fourier.gammaDt_coe
#print axioms GL3LLC.Fourier.finiteGaussSummand_dt
assert_no_sorry GL3LLC.Fourier.finiteGaussSummand_dt
#print axioms GL3LLC.Fourier.jetUnit_coeff
assert_no_sorry GL3LLC.Fourier.jetUnit_coeff
#print axioms GL3LLC.Fourier.jetEquiv
assert_no_sorry GL3LLC.Fourier.jetEquiv
#print axioms GL3LLC.Fourier.jetEquiv_apply
assert_no_sorry GL3LLC.Fourier.jetEquiv_apply
#print axioms GL3LLC.CubicQuadraticPullback.norm_square
assert_no_sorry GL3LLC.CubicQuadraticPullback.norm_square
#print axioms GL3LLC.LaurentEmbedding.Extension.discriminant_square
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.discriminant_square
#print axioms GL3LLC.FourierNewton.phase_split
assert_no_sorry GL3LLC.FourierNewton.phase_split
#print axioms GL3LLC.FourierNewton.newton
assert_no_sorry GL3LLC.FourierNewton.newton
#print axioms GL3LLC.FourierNewton.sum_inv_pow
assert_no_sorry GL3LLC.FourierNewton.sum_inv_pow
#print axioms GL3LLC.FourierNewton.sum_eval_inv_map
assert_no_sorry GL3LLC.FourierNewton.sum_eval_inv_map
#print axioms GL3LLC.FourierNewton.truncatedPhase_eq
assert_no_sorry GL3LLC.FourierNewton.truncatedPhase_eq
#print axioms GL3LLC.FourierNewton.polynomial_sum
assert_no_sorry GL3LLC.FourierNewton.polynomial_sum
#print axioms GL3LLC.FourierNewton.polynomial_sum_linear
assert_no_sorry GL3LLC.FourierNewton.polynomial_sum_linear
#print axioms GL3LLC.FourierNewton.linearSum_zero_inv
assert_no_sorry GL3LLC.FourierNewton.linearSum_zero_inv
#print axioms GL3LLC.Fourier.Q_geometric
assert_no_sorry GL3LLC.Fourier.Q_geometric
#print axioms GL3LLC.Fourier.Q_unramified
assert_no_sorry GL3LLC.Fourier.Q_unramified
#print axioms GL3LLC.Fourier.swan_unramified
assert_no_sorry GL3LLC.Fourier.swan_unramified
#print axioms GL3LLC.Fourier.Laumon.cycles_simple
assert_no_sorry GL3LLC.Fourier.Laumon.cycles_simple
#print axioms GL3LLC.Fourier.transform_simple
assert_no_sorry GL3LLC.Fourier.transform_simple
#print axioms GL3LLC.Fourier.input_properties
assert_no_sorry GL3LLC.Fourier.input_properties
#print axioms GL3LLC.Fourier.raw_properties
assert_no_sorry GL3LLC.Fourier.raw_properties
#print axioms GL3LLC.Fourier.basic_properties
assert_no_sorry GL3LLC.Fourier.basic_properties
#print axioms GL3LLC.Fourier.fourier_basic_properties
assert_no_sorry GL3LLC.Fourier.fourier_basic_properties
#print axioms GL3LLC.Fourier.critical_parameter
assert_no_sorry GL3LLC.Fourier.critical_parameter
#print axioms GL3LLC.Fourier.finite_inducing_line
assert_no_sorry GL3LLC.Fourier.finite_inducing_line
#print axioms GL3LLC.Fourier.unramified_induction
assert_no_sorry GL3LLC.Fourier.unramified_induction
#print axioms GL3LLC.Fourier.finite_input
assert_no_sorry GL3LLC.Fourier.finite_input
#print axioms GL3LLC.Fourier.legendre_kummer
assert_no_sorry GL3LLC.Fourier.legendre_kummer
#print axioms GL3LLC.CubicQuadraticPullback.compNorm
assert_no_sorry GL3LLC.CubicQuadraticPullback.compNorm
#print axioms GL3LLC.QuadraticNormCharacterProperties.quadraticNormCharacter_mul
assert_no_sorry GL3LLC.QuadraticNormCharacterProperties.quadraticNormCharacter_mul
#print axioms GL3LLC.QuadraticNormCharacterProperties.quadraticNormCharacter_symm
assert_no_sorry GL3LLC.QuadraticNormCharacterProperties.quadraticNormCharacter_symm
#print axioms GL3LLC.LaurentEmbedding.Extension.discriminant_compNorm
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.discriminant_compNorm
#print axioms GL3LLC.Fourier.stationaryLine_eq
assert_no_sorry GL3LLC.Fourier.stationaryLine_eq
#print axioms GL3LLC.LaurentEmbedding.Extension.discriminantDet_compNorm
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.discriminantDet_compNorm
#print axioms GL3LLC.Fourier.projection
assert_no_sorry GL3LLC.Fourier.projection
#print axioms GL3LLC.Fourier.undo_discriminant
assert_no_sorry GL3LLC.Fourier.undo_discriminant
#print axioms GL3LLC.Fourier.generic_induction
assert_no_sorry GL3LLC.Fourier.generic_induction
#print axioms GL3LLC.Fourier.deformed_induction
assert_no_sorry GL3LLC.Fourier.deformed_induction
#print axioms GL3LLC.WittPolar.exists_primitive
assert_no_sorry GL3LLC.WittPolar.exists_primitive
#print axioms GL3LLC.WittPolar.lift_character_cyclic
assert_no_sorry GL3LLC.WittPolar.lift_character_cyclic
#print axioms GL3LLC.LocalWeil.cyclic_trivialization
assert_no_sorry GL3LLC.LocalWeil.cyclic_trivialization
#print axioms GL3LLC.LaurentEmbedding.Extension.deformed_type
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.deformed_type
#print axioms GL3LLC.LaurentEmbedding.Extension.deformation_of_adapted
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.deformation_of_adapted
#print axioms GL3LLC.LaurentEmbedding.Extension.deformed_type_zero
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.deformed_type_zero
#print axioms GL3LLC.Fourier.cycleUnit_coeff
assert_no_sorry GL3LLC.Fourier.cycleUnit_coeff
#print axioms GL3LLC.Fourier.cycleUnit_character
assert_no_sorry GL3LLC.Fourier.cycleUnit_character
#print axioms GL3LLC.Fourier.linear_gauss
assert_no_sorry GL3LLC.Fourier.linear_gauss
#print axioms GL3LLC.Fourier.linear_unramified
assert_no_sorry GL3LLC.Fourier.linear_unramified
#print axioms GL3LLC.Fourier.traceSum_polynomial
assert_no_sorry GL3LLC.Fourier.traceSum_polynomial
#print axioms GL3LLC.Fourier.finiteGaussSum_norm_sq
assert_no_sorry GL3LLC.Fourier.finiteGaussSum_norm_sq
#print axioms GL3LLC.Fourier.inertia_det_twist
assert_no_sorry GL3LLC.Fourier.inertia_det_twist
#print axioms GL3LLC.Fourier.gauss_norm
assert_no_sorry GL3LLC.Fourier.gauss_norm
#print axioms GL3LLC.Fourier.rank_one_finite_formula
assert_no_sorry GL3LLC.Fourier.rank_one_finite_formula
#print axioms GL3LLC.Fourier.residuePsi_ne_one
assert_no_sorry GL3LLC.Fourier.residuePsi_ne_one
#print axioms GL3LLC.Fourier.dt_conductor
assert_no_sorry GL3LLC.Fourier.dt_conductor
#print axioms GL3LLC.Fourier.baseChange_conductor
assert_no_sorry GL3LLC.Fourier.baseChange_conductor
#print axioms GL3LLC.Fourier.baseChange_sw
assert_no_sorry GL3LLC.Fourier.baseChange_sw
#print axioms GL3LLC.Fourier.baseChange_tame
assert_no_sorry GL3LLC.Fourier.baseChange_tame
#print axioms GL3LLC.Fourier.baseChange_parameter
assert_no_sorry GL3LLC.Fourier.baseChange_parameter
#print axioms GL3LLC.Fourier.baseChange_constant
assert_no_sorry GL3LLC.Fourier.baseChange_constant
#print axioms GL3LLC.Fourier.baseChange_id
assert_no_sorry GL3LLC.Fourier.baseChange_id
#print axioms GL3LLC.Fourier.polynomial_approx
assert_no_sorry GL3LLC.Fourier.polynomial_approx
#print axioms GL3LLC.Fourier.dt_scale
assert_no_sorry GL3LLC.Fourier.dt_scale
#print axioms GL3LLC.Fourier.logDt_eq
assert_no_sorry GL3LLC.Fourier.logDt_eq
#print axioms GL3LLC.Fourier.trace_dt
assert_no_sorry GL3LLC.Fourier.trace_dt
#print axioms GL3LLC.FourierNewton.G_norm_sq
assert_no_sorry GL3LLC.FourierNewton.G_norm_sq
#print axioms GL3LLC.FourierNewton.G_ne_zero
assert_no_sorry GL3LLC.FourierNewton.G_ne_zero
#print axioms GL3LLC.LaurentConstants.Extension.degree
assert_no_sorry GL3LLC.LaurentConstants.Extension.degree
#print axioms GL3LLC.LaurentConstants.Extension.ramification
assert_no_sorry GL3LLC.LaurentConstants.Extension.ramification
#print axioms GL3LLC.LaurentConstants.Extension.residue
assert_no_sorry GL3LLC.LaurentConstants.Extension.residue
#print axioms GL3LLC.LaurentConstants.Extension.autEquiv
assert_no_sorry GL3LLC.LaurentConstants.Extension.autEquiv
#print axioms GL3LLC.LaurentConstants.Extension.norm_parameter
assert_no_sorry GL3LLC.LaurentConstants.Extension.norm_parameter
#print axioms GL3LLC.LaurentConstants.Extension.norm_constant
assert_no_sorry GL3LLC.LaurentConstants.Extension.norm_constant
#print axioms GL3LLC.LaurentConstants.Extension.trace_coeff
assert_no_sorry GL3LLC.LaurentConstants.Extension.trace_coeff
#print axioms GL3LLC.LaurentEmbedding.Extension.trace_residue_general
assert_no_sorry GL3LLC.LaurentEmbedding.Extension.trace_residue_general
#print axioms GL3LLC.Fourier.sigma_twist_swan
assert_no_sorry GL3LLC.Fourier.sigma_twist_swan
#print axioms GL3LLC.Fourier.smooth_line
assert_no_sorry GL3LLC.Fourier.smooth_line
#print axioms GL3LLC.Fourier.atParameter_rec
assert_no_sorry GL3LLC.Fourier.atParameter_rec
#print axioms GL3LLC.Fourier.irreducible_line
assert_no_sorry GL3LLC.Fourier.irreducible_line
#print axioms GL3LLC.Fourier.epsilon_line
assert_no_sorry GL3LLC.Fourier.epsilon_line
#print axioms GL3LLC.Fourier.line_artin
assert_no_sorry GL3LLC.Fourier.line_artin
#print axioms GL3LLC.Fourier.line_central
assert_no_sorry GL3LLC.Fourier.line_central
#print axioms GL3LLC.Fourier.line_swan
assert_no_sorry GL3LLC.Fourier.line_swan
#print axioms GL3LLC.Fourier.numerical_line
assert_no_sorry GL3LLC.Fourier.numerical_line
#print axioms GL3LLC.Fourier.linear_numerical
assert_no_sorry GL3LLC.Fourier.linear_numerical
#print axioms GL3LLC.Fourier.line_inertia_det
assert_no_sorry GL3LLC.Fourier.line_inertia_det
#print axioms GL3LLC.Fourier.unramified_frobenius
assert_no_sorry GL3LLC.Fourier.unramified_frobenius
#print axioms GL3LLC.Fourier.numerical_unramified
assert_no_sorry GL3LLC.Fourier.numerical_unramified
#print axioms GL3LLC.Fourier.numerical_eq
assert_no_sorry GL3LLC.Fourier.numerical_eq
#print axioms GL3LLC.Fourier.total_rank
assert_no_sorry GL3LLC.Fourier.total_rank
#print axioms GL3LLC.Fourier.artin_total
assert_no_sorry GL3LLC.Fourier.artin_total
#print axioms GL3LLC.Fourier.fromTwist_numerical
assert_no_sorry GL3LLC.Fourier.fromTwist_numerical
#print axioms GL3LLC.Fourier.phi_numerical
assert_no_sorry GL3LLC.Fourier.phi_numerical
#print axioms GL3LLC.Fourier.rank_one_bridge
assert_no_sorry GL3LLC.Fourier.rank_one_bridge
#print axioms GL3LLC.Fourier.lineD_formula
assert_no_sorry GL3LLC.Fourier.lineD_formula
#print axioms GL3LLC.Fourier.lineD_one
assert_no_sorry GL3LLC.Fourier.lineD_one
#print axioms GL3LLC.Fourier.traceDet_linear
assert_no_sorry GL3LLC.Fourier.traceDet_linear
#print axioms GL3LLC.Fourier.traceDet_polynomial
assert_no_sorry GL3LLC.Fourier.traceDet_polynomial
#print axioms GL3LLC.Fourier.traceDet_ne_zero
assert_no_sorry GL3LLC.Fourier.traceDet_ne_zero
#print axioms GL3LLC.Fourier.polynomial_ratio
assert_no_sorry GL3LLC.Fourier.polynomial_ratio
#print axioms GL3LLC.Fourier.familyTame_zero
assert_no_sorry GL3LLC.Fourier.familyTame_zero
#print axioms GL3LLC.Fourier.familyGamma_zero
assert_no_sorry GL3LLC.Fourier.familyGamma_zero
#print axioms GL3LLC.Fourier.family_parameter_zero
assert_no_sorry GL3LLC.Fourier.family_parameter_zero
#print axioms GL3LLC.Fourier.familyGamma_sw
assert_no_sorry GL3LLC.Fourier.familyGamma_sw
#print axioms GL3LLC.Fourier.constant_family
assert_no_sorry GL3LLC.Fourier.constant_family
#print axioms GL3LLC.Fourier.finite_induced
assert_no_sorry GL3LLC.Fourier.finite_induced
#print axioms GL3LLC.Fourier.finite_twist_induced
assert_no_sorry GL3LLC.Fourier.finite_twist_induced
#print axioms GL3LLC.Fourier.determinant_epsilon
assert_no_sorry GL3LLC.Fourier.determinant_epsilon
#print axioms GL3LLC.Fourier.determinant_epsilon_three
assert_no_sorry GL3LLC.Fourier.determinant_epsilon_three
#print axioms GL3LLC.Fourier.induced_inertia_finrank
assert_no_sorry GL3LLC.Fourier.induced_inertia_finrank
#print axioms GL3LLC.Fourier.induced_inertia_action
assert_no_sorry GL3LLC.Fourier.induced_inertia_action
#print axioms GL3LLC.Fourier.induced_inertia_det
assert_no_sorry GL3LLC.Fourier.induced_inertia_det
#print axioms GL3LLC.Fourier.induced_numerical
assert_no_sorry GL3LLC.Fourier.induced_numerical
#print axioms GL3LLC.Fourier.induction_compatibility
assert_no_sorry GL3LLC.Fourier.induction_compatibility
#print axioms GL3LLC.Fourier.induced_exponents
assert_no_sorry GL3LLC.Fourier.induced_exponents
#print axioms GL3LLC.Fourier.induced_scalar
assert_no_sorry GL3LLC.Fourier.induced_scalar
#print axioms GL3LLC.Fourier.substitution_scalar
assert_no_sorry GL3LLC.Fourier.substitution_scalar
#print axioms GL3LLC.Fourier.finite_extension_fourier
assert_no_sorry GL3LLC.Fourier.finite_extension_fourier
#print axioms GL3LLC.Fourier.numerical_iso
assert_no_sorry GL3LLC.Fourier.numerical_iso
#print axioms GL3LLC.Fourier.degree_one_induction
assert_no_sorry GL3LLC.Fourier.degree_one_induction
#print axioms GL3LLC.Fourier.degree_one_numerical
assert_no_sorry GL3LLC.Fourier.degree_one_numerical
#print axioms GL3LLC.Fourier.substitution_one
assert_no_sorry GL3LLC.Fourier.substitution_one
#print axioms GL3LLC.Fourier.rank_one_coordinate
assert_no_sorry GL3LLC.Fourier.rank_one_coordinate
#print axioms GL3LLC.LocalWeil.prime_twist_swan
assert_no_sorry GL3LLC.LocalWeil.prime_twist_swan
#print axioms GL3LLC.LocalWeil.central_scale_at
assert_no_sorry GL3LLC.LocalWeil.central_scale_at
#print axioms GL3LLC.RankThree.Weil.central_scale
assert_no_sorry GL3LLC.RankThree.Weil.central_scale
#print axioms GL3LLC.WittFormalTrivialization.solution_coeff
assert_no_sorry GL3LLC.WittFormalTrivialization.solution_coeff
#print axioms GL3LLC.WittFormalTrivialization.solution_spec
assert_no_sorry GL3LLC.WittFormalTrivialization.solution_spec
#print axioms GL3LLC.WittFormalTrivialization.solution_unique
assert_no_sorry GL3LLC.WittFormalTrivialization.solution_unique
#print axioms GL3LLC.WittFormalTrivialization.existsUnique
assert_no_sorry GL3LLC.WittFormalTrivialization.existsUnique
#print axioms GL3LLC.WittFormalTrivialization.solution_map
assert_no_sorry GL3LLC.WittFormalTrivialization.solution_map
#print axioms GL3LLC.WittFormalTrivialization.specialized_solution_spec
assert_no_sorry GL3LLC.WittFormalTrivialization.specialized_solution_spec
#print axioms GL3LLC.Fourier.symbol_degree
assert_no_sorry GL3LLC.Fourier.symbol_degree
#print axioms GL3LLC.Fourier.symbol_separable
assert_no_sorry GL3LLC.Fourier.symbol_separable
#print axioms GL3LLC.Fourier.symbol_minpoly
assert_no_sorry GL3LLC.Fourier.symbol_minpoly
#print axioms GL3LLC.Fourier.symbol_norm
assert_no_sorry GL3LLC.Fourier.symbol_norm
#print axioms GL3LLC.Fourier.symbol_value
assert_no_sorry GL3LLC.Fourier.symbol_value
#print axioms GL3LLC.Fourier.symbol_unramified
assert_no_sorry GL3LLC.Fourier.symbol_unramified
#print axioms GL3LLC.Fourier.exists_symbol_degree
assert_no_sorry GL3LLC.Fourier.exists_symbol_degree
#print axioms GL3LLC.Fourier.cubic_norm_depth
assert_no_sorry GL3LLC.Fourier.cubic_norm_depth
#print axioms GL3LLC.Fourier.sw_le_iff_trivial
assert_no_sorry GL3LLC.Fourier.sw_le_iff_trivial
#print axioms GL3LLC.Fourier.norm_sw_le
assert_no_sorry GL3LLC.Fourier.norm_sw_le
#print axioms GL3LLC.Fourier.mul_norm_sw_le
assert_no_sorry GL3LLC.Fourier.mul_norm_sw_le
#print axioms GL3LLC.Fourier.twistCoefficient_ord
assert_no_sorry GL3LLC.Fourier.twistCoefficient_ord
#print axioms GL3LLC.Fourier.twistCoefficient_map
assert_no_sorry GL3LLC.Fourier.twistCoefficient_map
#print axioms GL3LLC.Fourier.high_leading_residue
assert_no_sorry GL3LLC.Fourier.high_leading_residue
#print axioms GL3LLC.Fourier.low_leading_residue
assert_no_sorry GL3LLC.Fourier.low_leading_residue
#print axioms GL3LLC.Fourier.laurent_G
assert_no_sorry GL3LLC.Fourier.laurent_G
#print axioms GL3LLC.Fourier.low_G
assert_no_sorry GL3LLC.Fourier.low_G
#print axioms GL3LLC.Fourier.high_G
assert_no_sorry GL3LLC.Fourier.high_G
#print axioms GL3LLC.Fourier.high_stationary
assert_no_sorry GL3LLC.Fourier.high_stationary
#print axioms GL3LLC.Fourier.high_stationary_cube
assert_no_sorry GL3LLC.Fourier.high_stationary_cube
#print axioms GL3LLC.Fourier.central_formula
assert_no_sorry GL3LLC.Fourier.central_formula
#print axioms GL3LLC.Fourier.shifted_unit
assert_no_sorry GL3LLC.Fourier.shifted_unit
#print axioms GL3LLC.Fourier.shifted_residue
assert_no_sorry GL3LLC.Fourier.shifted_residue
#print axioms GL3LLC.Fourier.isUnit_iff_coeff_order
assert_no_sorry GL3LLC.Fourier.isUnit_iff_coeff_order
#print axioms GL3LLC.Fourier.unit_add_of_order_lt
assert_no_sorry GL3LLC.Fourier.unit_add_of_order_lt
#print axioms GL3LLC.Fourier.exists_substitution_of_domain
assert_no_sorry GL3LLC.Fourier.exists_substitution_of_domain
#print axioms GL3LLC.Fourier.exists_substitution
assert_no_sorry GL3LLC.Fourier.exists_substitution
#print axioms GL3LLC.Fourier.specializeUnit_order
assert_no_sorry GL3LLC.Fourier.specializeUnit_order
#print axioms GL3LLC.Fourier.leading_constant
assert_no_sorry GL3LLC.Fourier.leading_constant
#print axioms GL3LLC.Fourier.relativeResidue_spec
assert_no_sorry GL3LLC.Fourier.relativeResidue_spec
#print axioms GL3LLC.Fourier.deformed_orders
assert_no_sorry GL3LLC.Fourier.deformed_orders
#print axioms GL3LLC.Fourier.regular_shift
assert_no_sorry GL3LLC.Fourier.regular_shift
#print axioms GL3LLC.Fourier.norm_quadratic
assert_no_sorry GL3LLC.Fourier.norm_quadratic
#print axioms GL3LLC.Fourier.trace_absolute
assert_no_sorry GL3LLC.Fourier.trace_absolute
#print axioms GL3LLC.Fourier.weightFactor_ne_zero
assert_no_sorry GL3LLC.Fourier.weightFactor_ne_zero
#print axioms GL3LLC.Fourier.residualGauss_ne_zero
assert_no_sorry GL3LLC.Fourier.residualGauss_ne_zero
#print axioms GL3LLC.Fourier.Evaluation.decompose
assert_no_sorry GL3LLC.Fourier.Evaluation.decompose
#print axioms GL3LLC.Fourier.Evaluation.unitPart_ord
assert_no_sorry GL3LLC.Fourier.Evaluation.unitPart_ord
#print axioms GL3LLC.Fourier.Evaluation.tame_lines
assert_no_sorry GL3LLC.Fourier.Evaluation.tame_lines
#print axioms GL3LLC.Fourier.Evaluation.character_evaluation
assert_no_sorry GL3LLC.Fourier.Evaluation.character_evaluation
#print axioms GL3LLC.LocalWeil.scalar_swan_le
assert_no_sorry GL3LLC.LocalWeil.scalar_swan_le
#print axioms GL3LLC.LocalWeil.upperSet_antitone
assert_no_sorry GL3LLC.LocalWeil.upperSet_antitone
#print axioms GL3LLC.LocalWeil.upperSet_conj
assert_no_sorry GL3LLC.LocalWeil.upperSet_conj
#print axioms GL3LLC.LocalWeil.upperFixed_stable
assert_no_sorry GL3LLC.LocalWeil.upperFixed_stable
#print axioms GL3LLC.LocalWeil.upperFixed_dichotomy
assert_no_sorry GL3LLC.LocalWeil.upperFixed_dichotomy
#print axioms GL3LLC.Fourier.MinimalComplex.split_differentials
assert_no_sorry GL3LLC.Fourier.MinimalComplex.split_differentials
#print axioms GL3LLC.Fourier.MinimalComplex.exists_splitting
assert_no_sorry GL3LLC.Fourier.MinimalComplex.exists_splitting
#print axioms GL3LLC.Fourier.MinimalComplex.finite_free
assert_no_sorry GL3LLC.Fourier.MinimalComplex.finite_free
#print axioms GL3LLC.Fourier.MinimalComplex.base_change
assert_no_sorry GL3LLC.Fourier.MinimalComplex.base_change
#print axioms GL3LLC.Fourier.RelativeBasis.expansion_bijective
assert_no_sorry GL3LLC.Fourier.RelativeBasis.expansion_bijective
#print axioms GL3LLC.Fourier.RelativeBasis.powerBasis
assert_no_sorry GL3LLC.Fourier.RelativeBasis.powerBasis
#print axioms GL3LLC.Fourier.RelativeBasis.derivative_eq_mul_unit
assert_no_sorry GL3LLC.Fourier.RelativeBasis.derivative_eq_mul_unit
#print axioms GL3LLC.Fourier.RelativeBasis.principal_depth
assert_no_sorry GL3LLC.Fourier.RelativeBasis.principal_depth
#print axioms GL3LLC.Fourier.RelativeBasis.finite_etale
assert_no_sorry GL3LLC.Fourier.RelativeBasis.finite_etale
#print axioms GL3LLC.Fourier.RelativeBasis.exists_finite_etale
assert_no_sorry GL3LLC.Fourier.RelativeBasis.exists_finite_etale
#print axioms GL3LLC.Fourier.symbol_lift_unramified
assert_no_sorry GL3LLC.Fourier.symbol_lift_unramified
#print axioms GL3LLC.Fourier.symbol_geometric
assert_no_sorry GL3LLC.Fourier.symbol_geometric
#print axioms GL3LLC.Fourier.tame_symbol
assert_no_sorry GL3LLC.Fourier.tame_symbol
#print axioms GL3LLC.Fourier.match_of_induction
assert_no_sorry GL3LLC.Fourier.match_of_induction
#print axioms GL3LLC.Fourier.central_of_match
assert_no_sorry GL3LLC.Fourier.central_of_match
#print axioms GL3LLC.Fourier.generic_match
assert_no_sorry GL3LLC.Fourier.generic_match
#print axioms GL3LLC.Fourier.sigma_det_lt
assert_no_sorry GL3LLC.Fourier.sigma_det_lt
#print axioms GL3LLC.Fourier.sigma_det_bound
assert_no_sorry GL3LLC.Fourier.sigma_det_bound
#print axioms GL3LLC.Fourier.linearizes_of_fil
assert_no_sorry GL3LLC.Fourier.linearizes_of_fil
#print axioms GL3LLC.Fourier.linearizes_of_standard
assert_no_sorry GL3LLC.Fourier.linearizes_of_standard
#print axioms GL3LLC.Fourier.linearizes_baseChange
assert_no_sorry GL3LLC.Fourier.linearizes_baseChange
#print axioms GL3LLC.Fourier.exists_family_linearizer
assert_no_sorry GL3LLC.Fourier.exists_family_linearizer
#print axioms GL3LLC.Fourier.automorphic_value
assert_no_sorry GL3LLC.Fourier.automorphic_value
#print axioms GL3LLC.Fourier.gauss_lift
assert_no_sorry GL3LLC.Fourier.gauss_lift
#print axioms GL3LLC.Fourier.signed_residual_lift
assert_no_sorry GL3LLC.Fourier.signed_residual_lift
#print axioms GL3LLC.Fourier.gauss_family
assert_no_sorry GL3LLC.Fourier.gauss_family
#print axioms GL3LLC.Fourier.automorphic_family
assert_no_sorry GL3LLC.Fourier.automorphic_family
#print axioms GL3LLC.Fourier.zeroDet_spec
assert_no_sorry GL3LLC.Fourier.zeroDet_spec
#print axioms GL3LLC.Fourier.zeroDet_value
assert_no_sorry GL3LLC.Fourier.zeroDet_value
#print axioms GL3LLC.Fourier.zeroDet_tame
assert_no_sorry GL3LLC.Fourier.zeroDet_tame
#print axioms GL3LLC.Fourier.secondLine_tame
assert_no_sorry GL3LLC.Fourier.secondLine_tame
#print axioms GL3LLC.Fourier.determinantValue_eq
assert_no_sorry GL3LLC.Fourier.determinantValue_eq
#print axioms GL3LLC.Fourier.determinant_twist_bound
assert_no_sorry GL3LLC.Fourier.determinant_twist_bound
#print axioms GL3LLC.LocalWeil.upper_line
assert_no_sorry GL3LLC.LocalWeil.upper_line
#print axioms GL3LLC.LocalWeil.determinant_swan_le
assert_no_sorry GL3LLC.LocalWeil.determinant_swan_le
#print axioms GL3LLC.LocalWeil.upper_twist_bound
assert_no_sorry GL3LLC.LocalWeil.upper_twist_bound
#print axioms GL3LLC.LocalWeil.distinct_break_twist
assert_no_sorry GL3LLC.LocalWeil.distinct_break_twist
#print axioms GL3LLC.Fourier.determinantValue_parameter
assert_no_sorry GL3LLC.Fourier.determinantValue_parameter
#print axioms GL3LLC.LocalWeil.prime_det_lt
assert_no_sorry GL3LLC.LocalWeil.prime_det_lt
#print axioms GL3LLC.LocalWeil.prime_det_bound
assert_no_sorry GL3LLC.LocalWeil.prime_det_bound
#print axioms GL3LLC.LocalWeil.single_break
assert_no_sorry GL3LLC.LocalWeil.single_break
#print axioms GL3LLC.LocalWeil.upper_trivial
assert_no_sorry GL3LLC.LocalWeil.upper_trivial
#print axioms GL3LLC.WittPolar.IsCharacter.baseChange
assert_no_sorry GL3LLC.WittPolar.IsCharacter.baseChange
#print axioms GL3LLC.WittPolar.character_baseChange
assert_no_sorry GL3LLC.WittPolar.character_baseChange
#print axioms GL3LLC.WittPolar.represents_baseChange_iff
assert_no_sorry GL3LLC.WittPolar.represents_baseChange_iff
#print axioms GL3LLC.WittPolar.Represents.baseChange
assert_no_sorry GL3LLC.WittPolar.Represents.baseChange
#print axioms GL3LLC.Fourier.model_scalar
assert_no_sorry GL3LLC.Fourier.model_scalar
#print axioms GL3LLC.Fourier.Deformation.constantSeries_zero
assert_no_sorry GL3LLC.Fourier.Deformation.constantSeries_zero
#print axioms GL3LLC.WittPolar.small_eq_last
assert_no_sorry GL3LLC.WittPolar.small_eq_last
#print axioms GL3LLC.WittPolar.small_polar_one
assert_no_sorry GL3LLC.WittPolar.small_polar_one
#print axioms GL3LLC.WittPolar.small_polar_two
assert_no_sorry GL3LLC.WittPolar.small_polar_two
#print axioms GL3LLC.Fourier.Quartic.identity_one
assert_no_sorry GL3LLC.Fourier.Quartic.identity_one
#print axioms GL3LLC.Fourier.Quartic.identity_two
assert_no_sorry GL3LLC.Fourier.Quartic.identity_two
#print axioms GL3LLC.Fourier.Quartic.coefficients_one
assert_no_sorry GL3LLC.Fourier.Quartic.coefficients_one
#print axioms GL3LLC.Fourier.Quartic.coefficients_two
assert_no_sorry GL3LLC.Fourier.Quartic.coefficients_two
#print axioms GL3LLC.Fourier.Quartic.disk_phase_one
assert_no_sorry GL3LLC.Fourier.Quartic.disk_phase_one
#print axioms GL3LLC.Fourier.Quartic.disk_phase_two
assert_no_sorry GL3LLC.Fourier.Quartic.disk_phase_two
#print axioms GL3LLC.Fourier.Quartic.formal_one
assert_no_sorry GL3LLC.Fourier.Quartic.formal_one
#print axioms GL3LLC.Fourier.Quartic.formal_two
assert_no_sorry GL3LLC.Fourier.Quartic.formal_two
#print axioms GL3LLC.Fourier.Quartic.tailOne_five
assert_no_sorry GL3LLC.Fourier.Quartic.tailOne_five
#print axioms GL3LLC.Fourier.Quartic.tailOne_bound
assert_no_sorry GL3LLC.Fourier.Quartic.tailOne_bound
#print axioms GL3LLC.Fourier.Quartic.tailTwo_bound
assert_no_sorry GL3LLC.Fourier.Quartic.tailTwo_bound
#print axioms GL3LLC.Fourier.Quartic.center_aeval
assert_no_sorry GL3LLC.Fourier.Quartic.center_aeval
#print axioms GL3LLC.Fourier.Quartic.q_cube
assert_no_sorry GL3LLC.Fourier.Quartic.q_cube
#print axioms GL3LLC.Fourier.Quartic.centering
assert_no_sorry GL3LLC.Fourier.Quartic.centering
#print axioms GL3LLC.Fourier.Quartic.chart_phase
assert_no_sorry GL3LLC.Fourier.Quartic.chart_phase
#print axioms GL3LLC.Fourier.Quartic.center_difference
assert_no_sorry GL3LLC.Fourier.Quartic.center_difference
#print axioms GL3LLC.Fourier.Quartic.difference_equation
assert_no_sorry GL3LLC.Fourier.Quartic.difference_equation
#print axioms GL3LLC.Fourier.Quartic.center_derivative
assert_no_sorry GL3LLC.Fourier.Quartic.center_derivative
#print axioms GL3LLC.Fourier.Quartic.separable
assert_no_sorry GL3LLC.Fourier.Quartic.separable
#print axioms GL3LLC.Fourier.Quartic.center_order
assert_no_sorry GL3LLC.Fourier.Quartic.center_order
#print axioms GL3LLC.Fourier.Quartic.difference_order
assert_no_sorry GL3LLC.Fourier.Quartic.difference_order
#print axioms GL3LLC.Fourier.Quartic.scale_order
assert_no_sorry GL3LLC.Fourier.Quartic.scale_order
#print axioms GL3LLC.Fourier.Quartic.difference_scale
assert_no_sorry GL3LLC.Fourier.Quartic.difference_scale
#print axioms GL3LLC.Fourier.Quartic.quadratic_integral
assert_no_sorry GL3LLC.Fourier.Quartic.quadratic_integral
#print axioms GL3LLC.Fourier.Quartic.chart_order
assert_no_sorry GL3LLC.Fourier.Quartic.chart_order
#print axioms GL3LLC.Fourier.Quartic.chart_bound
assert_no_sorry GL3LLC.Fourier.Quartic.chart_bound
#print axioms GL3LLC.Fourier.Quartic.remainder_bound
assert_no_sorry GL3LLC.Fourier.Quartic.remainder_bound
#print axioms GL3LLC.Fourier.Quartic.chart_remainder
assert_no_sorry GL3LLC.Fourier.Quartic.chart_remainder
#print axioms GL3LLC.Fourier.Quartic.map_bounds
assert_no_sorry GL3LLC.Fourier.Quartic.map_bounds
#print axioms GL3LLC.Fourier.Quartic.exists_center_scale
assert_no_sorry GL3LLC.Fourier.Quartic.exists_center_scale
#print axioms GL3LLC.Fourier.Quartic.chart_henselian
assert_no_sorry GL3LLC.Fourier.Quartic.chart_henselian
#print axioms GL3LLC.Fourier.Quartic.exists_remainder
assert_no_sorry GL3LLC.Fourier.Quartic.exists_remainder
#print axioms GL3LLC.Fourier.Quartic.Reduction.congruence
assert_no_sorry GL3LLC.Fourier.Quartic.Reduction.congruence
#print axioms GL3LLC.Fourier.Quartic.reduce_one_at_center
assert_no_sorry GL3LLC.Fourier.Quartic.reduce_one_at_center
#print axioms GL3LLC.Fourier.Quartic.reduce_two_at_center
assert_no_sorry GL3LLC.Fourier.Quartic.reduce_two_at_center
#print axioms GL3LLC.Fourier.Quartic.reduction_one
assert_no_sorry GL3LLC.Fourier.Quartic.reduction_one
#print axioms GL3LLC.Fourier.Quartic.reduction_two
assert_no_sorry GL3LLC.Fourier.Quartic.reduction_two
#print axioms GL3LLC.Fourier.TamePower.degree
assert_no_sorry GL3LLC.Fourier.TamePower.degree
#print axioms GL3LLC.Fourier.TamePower.ramification
assert_no_sorry GL3LLC.Fourier.TamePower.ramification
#print axioms GL3LLC.Fourier.TamePower.residue
assert_no_sorry GL3LLC.Fourier.TamePower.residue
#print axioms GL3LLC.Fourier.TamePower.separable
assert_no_sorry GL3LLC.Fourier.TamePower.separable
#print axioms GL3LLC.Fourier.TamePower.param_power
assert_no_sorry GL3LLC.Fourier.TamePower.param_power
#print axioms GL3LLC.Fourier.TamePower.minpoly_uniformizer
assert_no_sorry GL3LLC.Fourier.TamePower.minpoly_uniformizer
#print axioms GL3LLC.Fourier.TamePower.norm_parameter
assert_no_sorry GL3LLC.Fourier.TamePower.norm_parameter
#print axioms GL3LLC.Fourier.TamePower.param_zpow
assert_no_sorry GL3LLC.Fourier.TamePower.param_zpow
#print axioms GL3LLC.Fourier.TamePower.embed_coeff_mul
assert_no_sorry GL3LLC.Fourier.TamePower.embed_coeff_mul
#print axioms GL3LLC.Fourier.TamePower.embed_coeff_neg
assert_no_sorry GL3LLC.Fourier.TamePower.embed_coeff_neg
#print axioms GL3LLC.Fourier.TamePower.derivative_param
assert_no_sorry GL3LLC.Fourier.TamePower.derivative_param
#print axioms GL3LLC.Fourier.TamePower.trace_coeff_zero
assert_no_sorry GL3LLC.Fourier.TamePower.trace_coeff_zero
#print axioms GL3LLC.Fourier.TamePower.separable_of_modEq
assert_no_sorry GL3LLC.Fourier.TamePower.separable_of_modEq
#print axioms GL3LLC.Fourier.TamePower.trace_psi
assert_no_sorry GL3LLC.Fourier.TamePower.trace_psi
#print axioms GL3LLC.Fourier.TamePower.pull_parameter
assert_no_sorry GL3LLC.Fourier.TamePower.pull_parameter
#print axioms GL3LLC.Fourier.TamePower.sw_pull
assert_no_sorry GL3LLC.Fourier.TamePower.sw_pull
#print axioms GL3LLC.Fourier.TamePower.linearizes
assert_no_sorry GL3LLC.Fourier.TamePower.linearizes
#print axioms GL3LLC.Fourier.TamePower.odd_splitting_degree
assert_no_sorry GL3LLC.Fourier.TamePower.odd_splitting_degree
#print axioms GL3LLC.Fourier.TamePower.exists_odd_galois
assert_no_sorry GL3LLC.Fourier.TamePower.exists_odd_galois
#print axioms GL3LLC.Fourier.TameBranch.rho_identity
assert_no_sorry GL3LLC.Fourier.TameBranch.rho_identity
#print axioms GL3LLC.Fourier.TameBranch.phase_translation
assert_no_sorry GL3LLC.Fourier.TameBranch.phase_translation
#print axioms GL3LLC.Fourier.TameBranch.branch_unit
assert_no_sorry GL3LLC.Fourier.TameBranch.branch_unit
#print axioms GL3LLC.Fourier.TameBranch.rho_henselian
assert_no_sorry GL3LLC.Fourier.TameBranch.rho_henselian
#print axioms GL3LLC.Fourier.TameBranch.as_henselian
assert_no_sorry GL3LLC.Fourier.TameBranch.as_henselian
#print axioms GL3LLC.Fourier.TameBranch.rho_map
assert_no_sorry GL3LLC.Fourier.TameBranch.rho_map
#print axioms GL3LLC.Fourier.TameBranch.as_map
assert_no_sorry GL3LLC.Fourier.TameBranch.as_map
#print axioms GL3LLC.Fourier.TameBranch.eta_one
assert_no_sorry GL3LLC.Fourier.TameBranch.eta_one
#print axioms GL3LLC.Fourier.TameBranch.eta_two
assert_no_sorry GL3LLC.Fourier.TameBranch.eta_two
#print axioms GL3LLC.Fourier.TameBranch.c_bound
assert_no_sorry GL3LLC.Fourier.TameBranch.c_bound
#print axioms GL3LLC.Fourier.TameBranch.eta_one_bound
assert_no_sorry GL3LLC.Fourier.TameBranch.eta_one_bound
#print axioms GL3LLC.Fourier.TameBranch.eta_two_bound
assert_no_sorry GL3LLC.Fourier.TameBranch.eta_two_bound
#print axioms GL3LLC.Fourier.TameBranch.rho_unique
assert_no_sorry GL3LLC.Fourier.TameBranch.rho_unique
#print axioms GL3LLC.Fourier.TameBranch.as_unique
assert_no_sorry GL3LLC.Fourier.TameBranch.as_unique
#print axioms GL3LLC.Fourier.TameBranch.pow_order
assert_no_sorry GL3LLC.Fourier.TameBranch.pow_order
#print axioms GL3LLC.Fourier.TameBranch.rho_order
assert_no_sorry GL3LLC.Fourier.TameBranch.rho_order
#print axioms GL3LLC.Fourier.TameBranch.phase_bound
assert_no_sorry GL3LLC.Fourier.TameBranch.phase_bound
#print axioms GL3LLC.Fourier.TameBranch.branch
assert_no_sorry GL3LLC.Fourier.TameBranch.branch
#print axioms GL3LLC.Fourier.TameBranch.branch_map
assert_no_sorry GL3LLC.Fourier.TameBranch.branch_map
#print axioms GL3LLC.CloseFields.laurentCoordinates_X
assert_no_sorry GL3LLC.CloseFields.laurentCoordinates_X
#print axioms GL3LLC.CloseFields.laurentCoordinates_C
assert_no_sorry GL3LLC.CloseFields.laurentCoordinates_C
#print axioms GL3LLC.CloseFields.laurentCoordinates_single
assert_no_sorry GL3LLC.CloseFields.laurentCoordinates_single
#print axioms GL3LLC.CloseFields.laurentCoordinates_mem_lattice
assert_no_sorry GL3LLC.CloseFields.laurentCoordinates_mem_lattice
#print axioms GL3LLC.CloseFields.laurentCoordinates_ord
assert_no_sorry GL3LLC.CloseFields.laurentCoordinates_ord
#print axioms GL3LLC.CloseFields.continuous_laurentCoordinates
assert_no_sorry GL3LLC.CloseFields.continuous_laurentCoordinates
#print axioms GL3LLC.CloseFields.continuous_laurentCoordinates_symm
assert_no_sorry GL3LLC.CloseFields.continuous_laurentCoordinates_symm
#print axioms GL3LLC.GeneralIwahori.entryDepth_dual
assert_no_sorry GL3LLC.GeneralIwahori.entryDepth_dual
#print axioms GL3LLC.GeneralIwahori.entryDepth_mul
assert_no_sorry GL3LLC.GeneralIwahori.entryDepth_mul
#print axioms GL3LLC.GeneralIwahori.sum_entryDepth
assert_no_sorry GL3LLC.GeneralIwahori.sum_entryDepth
#print axioms GL3LLC.GeneralIwahori.mul_mem
assert_no_sorry GL3LLC.GeneralIwahori.mul_mem
#print axioms GL3LLC.GeneralIwahori.trace_mem
assert_no_sorry GL3LLC.GeneralIwahori.trace_mem
#print axioms GL3LLC.GeneralIwahori.trace_dual
assert_no_sorry GL3LLC.GeneralIwahori.trace_dual
#print axioms GL3LLC.GeneralIwahori.det_mem_lattice
assert_no_sorry GL3LLC.GeneralIwahori.det_mem_lattice
#print axioms GL3LLC.GeneralIwahori.ord_det_one_add_eq_zero
assert_no_sorry GL3LLC.GeneralIwahori.ord_det_one_add_eq_zero
#print axioms GL3LLC.GeneralIwahori.inv_sub_one_mem
assert_no_sorry GL3LLC.GeneralIwahori.inv_sub_one_mem
#print axioms GL3LLC.GeneralIwahori.ord_det_of_mem_U
assert_no_sorry GL3LLC.GeneralIwahori.ord_det_of_mem_U
#print axioms GL3LLC.GeneralIwahori.maps_chain_iff
assert_no_sorry GL3LLC.GeneralIwahori.maps_chain_iff
#print axioms GL3LLC.GeneralIwahori.shift_iff
assert_no_sorry GL3LLC.GeneralIwahori.shift_iff
#print axioms GL3LLC.GeneralIwahori.ord_det_shift
assert_no_sorry GL3LLC.GeneralIwahori.ord_det_shift
#print axioms GL3LLC.GeneralIwahori.shifted_layer_iff
assert_no_sorry GL3LLC.GeneralIwahori.shifted_layer_iff
#print axioms GL3LLC.GeneralIwahori.shifted_det_order
assert_no_sorry GL3LLC.GeneralIwahori.shifted_det_order
#print axioms GL3LLC.GeneralIwahori.isCompact_U
assert_no_sorry GL3LLC.GeneralIwahori.isCompact_U
#print axioms GL3LLC.GeneralIwahori.isOpen_U
assert_no_sorry GL3LLC.GeneralIwahori.isOpen_U
#print axioms GL3LLC.GeneralIwahori.test_schwartz
assert_no_sorry GL3LLC.GeneralIwahori.test_schwartz
#print axioms GL3LLC.GeneralIwahori.orthogonality
assert_no_sorry GL3LLC.GeneralIwahori.orthogonality
#print axioms GL3LLC.GeneralIwahori.fourier_test
assert_no_sorry GL3LLC.GeneralIwahori.fourier_test
#print axioms GL3LLC.GeneralIwahori.dual_volume
assert_no_sorry GL3LLC.GeneralIwahori.dual_volume
#print axioms GL3LLC.GeneralIwahori.LinearPhase.on_U
assert_no_sorry GL3LLC.GeneralIwahori.LinearPhase.on_U
#print axioms GL3LLC.GeneralIwahori.eigenfunctional
assert_no_sorry GL3LLC.GeneralIwahori.eigenfunctional
#print axioms GL3LLC.GeneralIwahori.exists_coefficient
assert_no_sorry GL3LLC.GeneralIwahori.exists_coefficient
#print axioms GL3LLC.GeneralIwahori.exists_fixed_coefficient
assert_no_sorry GL3LLC.GeneralIwahori.exists_fixed_coefficient
#print axioms GL3LLC.AffineEtale.Loop.transport_independent
assert_no_sorry GL3LLC.AffineEtale.Loop.transport_independent
#print axioms GL3LLC.AffineEtale.frobenius_apply
assert_no_sorry GL3LLC.AffineEtale.frobenius_apply
#print axioms GL3LLC.AffineEtale.fiberEquiv_comp
assert_no_sorry GL3LLC.AffineEtale.fiberEquiv_comp
#print axioms GL3LLC.AffineEtale.Loop.restrict_transport
assert_no_sorry GL3LLC.AffineEtale.Loop.restrict_transport
#print axioms GL3LLC.AffineEtale.Loop.continuous_restrict
assert_no_sorry GL3LLC.AffineEtale.Loop.continuous_restrict
#print axioms GL3LLC.AffineEtale.restrict_galois
assert_no_sorry GL3LLC.AffineEtale.restrict_galois
#print axioms GL3LLC.AffineEtale.restrict_frobenius
assert_no_sorry GL3LLC.AffineEtale.restrict_frobenius
#print axioms GL3LLC.AffineEtale.restrict_closed
assert_no_sorry GL3LLC.AffineEtale.restrict_closed
#print axioms GL3LLC.AffineEtale.frobenius_pow_apply
assert_no_sorry GL3LLC.AffineEtale.frobenius_pow_apply
#print axioms GL3LLC.AffineEtale.frobenius_extend
assert_no_sorry GL3LLC.AffineEtale.frobenius_extend
#print axioms GL3LLC.Fourier.exists_deformation
assert_no_sorry GL3LLC.Fourier.exists_deformation
#print axioms GL3LLC.Fourier.weil_factor
assert_no_sorry GL3LLC.Fourier.weil_factor
#print axioms GL3LLC.Fourier.Deformation.open_nonempty
assert_no_sorry GL3LLC.Fourier.Deformation.open_nonempty
#print axioms GL3LLC.Fourier.Deformation.locus_ne
assert_no_sorry GL3LLC.Fourier.Deformation.locus_ne
#print axioms GL3LLC.Fourier.Deformation.T_order
assert_no_sorry GL3LLC.Fourier.Deformation.T_order
#print axioms GL3LLC.Fourier.Deformation.T_leading
assert_no_sorry GL3LLC.Fourier.Deformation.T_leading
#print axioms GL3LLC.Fourier.Deformation.degree
assert_no_sorry GL3LLC.Fourier.Deformation.degree
#print axioms GL3LLC.Fourier.Deformation.sw_inducing
assert_no_sorry GL3LLC.Fourier.Deformation.sw_inducing
#print axioms GL3LLC.Fourier.Deformation.sw_initial
assert_no_sorry GL3LLC.Fourier.Deformation.sw_initial
#print axioms GL3LLC.WittPolar.represents_last_iff
assert_no_sorry GL3LLC.WittPolar.represents_last_iff
#print axioms GL3LLC.Fourier.Deformation.fiber_zero
assert_no_sorry GL3LLC.Fourier.Deformation.fiber_zero
#print axioms GL3LLC.Fourier.Deformation.exists_adapted
assert_no_sorry GL3LLC.Fourier.Deformation.exists_adapted
#print axioms GL3LLC.Fourier.Deformation.match_on_open
assert_no_sorry GL3LLC.Fourier.Deformation.match_on_open
#print axioms GL3LLC.Fourier.Deformation.determinant_comparison
assert_no_sorry GL3LLC.Fourier.Deformation.determinant_comparison
#print axioms GL3LLC.Fourier.Deformation.twisted_swan
assert_no_sorry GL3LLC.Fourier.Deformation.twisted_swan
#print axioms GL3LLC.Fourier.Deformation.weil_value
assert_no_sorry GL3LLC.Fourier.Deformation.weil_value
#print axioms GL3LLC.Fourier.Deformation.auto_value
assert_no_sorry GL3LLC.Fourier.Deformation.auto_value
#print axioms GL3LLC.Fourier.Deformation.value_comparison
assert_no_sorry GL3LLC.Fourier.Deformation.value_comparison
#print axioms GL3LLC.Fourier.Deformation.relative_unit
assert_no_sorry GL3LLC.Fourier.Deformation.relative_unit
#print axioms GL3LLC.WittPolar.critical_eq_of_represents
assert_no_sorry GL3LLC.WittPolar.critical_eq_of_represents
#print axioms GL3LLC.WittPolar.length_one_representative
assert_no_sorry GL3LLC.WittPolar.length_one_representative
#print axioms GL3LLC.WittPolar.polar_one
assert_no_sorry GL3LLC.WittPolar.polar_one
#print axioms GL3LLC.WittPolar.polar_two
assert_no_sorry GL3LLC.WittPolar.polar_two
#print axioms GL3LLC.AffineEtale.open_surjective
assert_no_sorry GL3LLC.AffineEtale.open_surjective
#print axioms GL3LLC.AffineEtale.detect
assert_no_sorry GL3LLC.AffineEtale.detect
#print axioms GL3LLC.AffineEtale.trivial_on_open
assert_no_sorry GL3LLC.AffineEtale.trivial_on_open
#print axioms GL3LLC.AffineEtale.reductions_detect
assert_no_sorry GL3LLC.AffineEtale.reductions_detect
#print axioms GL3LLC.AffineEtale.Character.value_eq
assert_no_sorry GL3LLC.AffineEtale.Character.value_eq
#print axioms GL3LLC.AffineEtale.Character.value_extend
assert_no_sorry GL3LLC.AffineEtale.Character.value_extend
#print axioms GL3LLC.AffineEtale.Character.value_pull
assert_no_sorry GL3LLC.AffineEtale.Character.value_pull
#print axioms GL3LLC.AffineEtale.Character.value_tensor
assert_no_sorry GL3LLC.AffineEtale.Character.value_tensor
#print axioms GL3LLC.AffineEtale.Character.value_dual
assert_no_sorry GL3LLC.AffineEtale.Character.value_dual
#print axioms GL3LLC.AffineEtale.Character.value_constant
assert_no_sorry GL3LLC.AffineEtale.Character.value_constant

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations, [
      ``GL3LLC.Fourier.model_scalar,
      ``GL3LLC.Fourier.Deformation.constantSeries_zero,
      ``GL3LLC.WittPolar.small_eq_last,
      ``GL3LLC.WittPolar.small_polar_one,
      ``GL3LLC.WittPolar.small_polar_two,
      ``GL3LLC.Fourier.Quartic.identity_one,
      ``GL3LLC.Fourier.Quartic.identity_two,
      ``GL3LLC.Fourier.Quartic.coefficients_one,
      ``GL3LLC.Fourier.Quartic.coefficients_two,
      ``GL3LLC.Fourier.Quartic.disk_phase_one,
      ``GL3LLC.Fourier.Quartic.disk_phase_two,
      ``GL3LLC.Fourier.Quartic.formal_one,
      ``GL3LLC.Fourier.Quartic.formal_two,
      ``GL3LLC.Fourier.Quartic.tailOne_five,
      ``GL3LLC.Fourier.Quartic.tailOne_bound,
      ``GL3LLC.Fourier.Quartic.tailTwo_bound,
      ``GL3LLC.Fourier.Quartic.center_aeval,
      ``GL3LLC.Fourier.Quartic.q_cube,
      ``GL3LLC.Fourier.Quartic.centering,
      ``GL3LLC.Fourier.Quartic.chart_phase,
      ``GL3LLC.Fourier.Quartic.center_difference,
      ``GL3LLC.Fourier.Quartic.difference_equation,
      ``GL3LLC.Fourier.Quartic.center_derivative,
      ``GL3LLC.Fourier.Quartic.separable,
      ``GL3LLC.Fourier.Quartic.center_order,
      ``GL3LLC.Fourier.Quartic.difference_order,
      ``GL3LLC.Fourier.Quartic.scale_order,
      ``GL3LLC.Fourier.Quartic.difference_scale,
      ``GL3LLC.Fourier.Quartic.quadratic_integral,
      ``GL3LLC.Fourier.Quartic.chart_order,
      ``GL3LLC.Fourier.Quartic.chart_bound,
      ``GL3LLC.Fourier.Quartic.remainder_bound,
      ``GL3LLC.Fourier.Quartic.chart_remainder,
      ``GL3LLC.Fourier.Quartic.map_bounds,
      ``GL3LLC.Fourier.Quartic.exists_center_scale,
      ``GL3LLC.Fourier.Quartic.chart_henselian,
      ``GL3LLC.Fourier.Quartic.exists_remainder,
      ``GL3LLC.Fourier.Quartic.Reduction.congruence,
      ``GL3LLC.Fourier.Quartic.reduce_one_at_center,
      ``GL3LLC.Fourier.Quartic.reduce_two_at_center,
      ``GL3LLC.Fourier.Quartic.reduction_one,
      ``GL3LLC.Fourier.Quartic.reduction_two,
      ``GL3LLC.Fourier.TamePower.degree,
      ``GL3LLC.Fourier.TamePower.ramification,
      ``GL3LLC.Fourier.TamePower.residue,
      ``GL3LLC.Fourier.TamePower.separable,
      ``GL3LLC.Fourier.TamePower.param_power,
      ``GL3LLC.Fourier.TamePower.minpoly_uniformizer,
      ``GL3LLC.Fourier.TamePower.norm_parameter,
      ``GL3LLC.Fourier.TamePower.param_zpow,
      ``GL3LLC.Fourier.TamePower.embed_coeff_mul,
      ``GL3LLC.Fourier.TamePower.embed_coeff_neg,
      ``GL3LLC.Fourier.TamePower.derivative_param,
      ``GL3LLC.Fourier.TamePower.trace_coeff_zero,
      ``GL3LLC.Fourier.TamePower.separable_of_modEq,
      ``GL3LLC.Fourier.TamePower.trace_psi,
      ``GL3LLC.Fourier.TamePower.pull_parameter,
      ``GL3LLC.Fourier.TamePower.sw_pull,
      ``GL3LLC.Fourier.TamePower.linearizes,
      ``GL3LLC.Fourier.TamePower.odd_splitting_degree,
      ``GL3LLC.Fourier.TamePower.exists_odd_galois,
      ``GL3LLC.Fourier.TameBranch.rho_identity,
      ``GL3LLC.Fourier.TameBranch.phase_translation,
      ``GL3LLC.Fourier.TameBranch.branch_unit,
      ``GL3LLC.Fourier.TameBranch.rho_henselian,
      ``GL3LLC.Fourier.TameBranch.as_henselian,
      ``GL3LLC.Fourier.TameBranch.rho_map,
      ``GL3LLC.Fourier.TameBranch.as_map,
      ``GL3LLC.Fourier.TameBranch.eta_one,
      ``GL3LLC.Fourier.TameBranch.eta_two,
      ``GL3LLC.Fourier.TameBranch.c_bound,
      ``GL3LLC.Fourier.TameBranch.eta_one_bound,
      ``GL3LLC.Fourier.TameBranch.eta_two_bound,
      ``GL3LLC.Fourier.TameBranch.rho_unique,
      ``GL3LLC.Fourier.TameBranch.as_unique,
      ``GL3LLC.Fourier.TameBranch.pow_order,
      ``GL3LLC.Fourier.TameBranch.rho_order,
      ``GL3LLC.Fourier.TameBranch.phase_bound,
      ``GL3LLC.Fourier.TameBranch.branch,
      ``GL3LLC.Fourier.TameBranch.branch_map,
      ``GL3LLC.CloseFields.laurentCoordinates_X,
      ``GL3LLC.CloseFields.laurentCoordinates_C,
      ``GL3LLC.CloseFields.laurentCoordinates_single,
      ``GL3LLC.CloseFields.laurentCoordinates_mem_lattice,
      ``GL3LLC.CloseFields.laurentCoordinates_ord,
      ``GL3LLC.CloseFields.continuous_laurentCoordinates,
      ``GL3LLC.CloseFields.continuous_laurentCoordinates_symm,
      ``GL3LLC.GeneralIwahori.entryDepth_dual,
      ``GL3LLC.GeneralIwahori.entryDepth_mul,
      ``GL3LLC.GeneralIwahori.sum_entryDepth,
      ``GL3LLC.GeneralIwahori.mul_mem,
      ``GL3LLC.GeneralIwahori.trace_mem,
      ``GL3LLC.GeneralIwahori.trace_dual,
      ``GL3LLC.GeneralIwahori.det_mem_lattice,
      ``GL3LLC.GeneralIwahori.ord_det_one_add_eq_zero,
      ``GL3LLC.GeneralIwahori.inv_sub_one_mem,
      ``GL3LLC.GeneralIwahori.ord_det_of_mem_U,
      ``GL3LLC.GeneralIwahori.maps_chain_iff,
      ``GL3LLC.GeneralIwahori.shift_iff,
      ``GL3LLC.GeneralIwahori.ord_det_shift,
      ``GL3LLC.GeneralIwahori.shifted_layer_iff,
      ``GL3LLC.GeneralIwahori.shifted_det_order,
      ``GL3LLC.GeneralIwahori.isCompact_U,
      ``GL3LLC.GeneralIwahori.isOpen_U,
      ``GL3LLC.GeneralIwahori.test_schwartz,
      ``GL3LLC.GeneralIwahori.orthogonality,
      ``GL3LLC.GeneralIwahori.fourier_test,
      ``GL3LLC.GeneralIwahori.dual_volume,
      ``GL3LLC.GeneralIwahori.LinearPhase.on_U,
      ``GL3LLC.GeneralIwahori.eigenfunctional,
      ``GL3LLC.GeneralIwahori.exists_coefficient,
      ``GL3LLC.GeneralIwahori.exists_fixed_coefficient,
      ``GL3LLC.AffineEtale.Loop.transport_independent,
      ``GL3LLC.AffineEtale.frobenius_apply,
      ``GL3LLC.AffineEtale.fiberEquiv_comp,
      ``GL3LLC.AffineEtale.Loop.restrict_transport,
      ``GL3LLC.AffineEtale.Loop.continuous_restrict,
      ``GL3LLC.AffineEtale.restrict_galois,
      ``GL3LLC.AffineEtale.restrict_frobenius,
      ``GL3LLC.AffineEtale.restrict_closed,
      ``GL3LLC.AffineEtale.frobenius_pow_apply,
      ``GL3LLC.AffineEtale.frobenius_extend]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.exists_deformation]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.weil_factor]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Deformation.open_nonempty,
      ``GL3LLC.Fourier.Deformation.locus_ne,
      ``GL3LLC.Fourier.Deformation.T_order,
      ``GL3LLC.Fourier.Deformation.T_leading,
      ``GL3LLC.Fourier.Deformation.degree]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.sw_inducing]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.sw_initial,
      ``GL3LLC.WittPolar.represents_last_iff]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.fiber_zero]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.exists_adapted]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.match_on_open,
      ``GL3LLC.Fourier.Deformation.determinant_comparison]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.twisted_swan]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.weil_value]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.auto_value]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.value_comparison]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Deformation.relative_unit]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.WittPolar.critical_eq_of_represents,
      ``GL3LLC.WittPolar.length_one_representative,
      ``GL3LLC.WittPolar.polar_one,
      ``GL3LLC.WittPolar.polar_two]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.generic_surjective], [
      ``GL3LLC.AffineEtale.open_surjective]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists], [
      ``GL3LLC.AffineEtale.detect,
      ``GL3LLC.AffineEtale.trivial_on_open,
      ``GL3LLC.AffineEtale.reductions_detect]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists], [
      ``GL3LLC.AffineEtale.Character.value_eq,
      ``GL3LLC.AffineEtale.Character.value_extend,
      ``GL3LLC.AffineEtale.Character.value_pull,
      ``GL3LLC.AffineEtale.Character.value_tensor,
      ``GL3LLC.AffineEtale.Character.value_dual,
      ``GL3LLC.AffineEtale.Character.value_constant])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.GeneralIwahori.shell_lower
assert_no_sorry GL3LLC.GeneralIwahori.shell_lower
#print axioms GL3LLC.GeneralIwahori.shell_exact
assert_no_sorry GL3LLC.GeneralIwahori.shell_exact
#print axioms GL3LLC.GeneralIwahori.primal
assert_no_sorry GL3LLC.GeneralIwahori.primal
#print axioms GL3LLC.GeneralIwahori.shift_unit
assert_no_sorry GL3LLC.GeneralIwahori.shift_unit
#print axioms GL3LLC.GeneralIwahori.supercuspidal_three
assert_no_sorry GL3LLC.GeneralIwahori.supercuspidal_three
#print axioms GL3LLC.Fourier.Quartic.coordinate_depth
assert_no_sorry GL3LLC.Fourier.Quartic.coordinate_depth
#print axioms GL3LLC.Fourier.Quartic.eta_depth
assert_no_sorry GL3LLC.Fourier.Quartic.eta_depth
#print axioms GL3LLC.Fourier.Quartic.branch_of_deep_eta
assert_no_sorry GL3LLC.Fourier.Quartic.branch_of_deep_eta
#print axioms GL3LLC.Fourier.Quartic.branch_two
assert_no_sorry GL3LLC.Fourier.Quartic.branch_two
#print axioms GL3LLC.Fourier.Quartic.branch_one
assert_no_sorry GL3LLC.Fourier.Quartic.branch_one
#print axioms GL3LLC.Fourier.Quartic.Branch.generic_translation
assert_no_sorry GL3LLC.Fourier.Quartic.Branch.generic_translation
#print axioms GL3LLC.Fourier.Quartic.Branch.equivariant
assert_no_sorry GL3LLC.Fourier.Quartic.Branch.equivariant
#print axioms GL3LLC.Fourier.Quartic.source_branch
assert_no_sorry GL3LLC.Fourier.Quartic.source_branch
#print axioms GL3LLC.Fourier.Quartic.Reduction.tame_one
assert_no_sorry GL3LLC.Fourier.Quartic.Reduction.tame_one
#print axioms GL3LLC.Fourier.Quartic.Reduction.tame_two
assert_no_sorry GL3LLC.Fourier.Quartic.Reduction.tame_two
#print axioms GL3LLC.Fourier.Quartic.SourceBranch.eval
assert_no_sorry GL3LLC.Fourier.Quartic.SourceBranch.eval
#print axioms GL3LLC.Fourier.Quartic.SourceBranch.translation
assert_no_sorry GL3LLC.Fourier.Quartic.SourceBranch.translation
#print axioms GL3LLC.Fourier.Quartic.SourceBranch.map
assert_no_sorry GL3LLC.Fourier.Quartic.SourceBranch.map
#print axioms GL3LLC.Fourier.Quartic.SourceBranch.unique
assert_no_sorry GL3LLC.Fourier.Quartic.SourceBranch.unique
#print axioms GL3LLC.Fourier.Quartic.chart_extension
assert_no_sorry GL3LLC.Fourier.Quartic.chart_extension
#print axioms GL3LLC.Fourier.Quartic.chart_conjugation
assert_no_sorry GL3LLC.Fourier.Quartic.chart_conjugation
#print axioms GL3LLC.AffineEtale.card_const
assert_no_sorry GL3LLC.AffineEtale.card_const
#print axioms GL3LLC.AffineEtale.degree_eval
assert_no_sorry GL3LLC.AffineEtale.degree_eval
#print axioms GL3LLC.AffineEtale.AS.etale
assert_no_sorry GL3LLC.AffineEtale.AS.etale
#print axioms GL3LLC.AffineEtale.AS.equation
assert_no_sorry GL3LLC.AffineEtale.AS.equation
#print axioms GL3LLC.AffineEtale.AS.fiber_nonempty
assert_no_sorry GL3LLC.AffineEtale.AS.fiber_nonempty
#print axioms GL3LLC.AffineEtale.AS.translate
assert_no_sorry GL3LLC.AffineEtale.AS.translate
#print axioms GL3LLC.AffineEtale.AS.shift_path
assert_no_sorry GL3LLC.AffineEtale.AS.shift_path
#print axioms GL3LLC.AffineEtale.AS.displacement_add
assert_no_sorry GL3LLC.AffineEtale.AS.displacement_add
#print axioms GL3LLC.AffineEtale.AS.displacement_path
assert_no_sorry GL3LLC.AffineEtale.AS.displacement_path
#print axioms GL3LLC.AffineEtale.AS.trace_shift
assert_no_sorry GL3LLC.AffineEtale.AS.trace_shift
#print axioms GL3LLC.Fourier.RelativeBasis.norm_map_of_basis
assert_no_sorry GL3LLC.Fourier.RelativeBasis.norm_map_of_basis
#print axioms GL3LLC.Fourier.RelativeBasis.integralNorm_X
assert_no_sorry GL3LLC.Fourier.RelativeBasis.integralNorm_X
#print axioms GL3LLC.Fourier.RelativeBasis.integralNorm_specialize
assert_no_sorry GL3LLC.Fourier.RelativeBasis.integralNorm_specialize
#print axioms GL3LLC.CubicNormalOverfield.odd_finrank
assert_no_sorry GL3LLC.CubicNormalOverfield.odd_finrank
#print axioms GL3LLC.LocalWeil.points_equiv_overfield
assert_no_sorry GL3LLC.LocalWeil.points_equiv_overfield
#print axioms GL3LLC.OddGroupDual.invariants_eq_bot
assert_no_sorry GL3LLC.OddGroupDual.invariants_eq_bot
#print axioms GL3LLC.OddGroupDual.sum_character_eq_zero
assert_no_sorry GL3LLC.OddGroupDual.sum_character_eq_zero
#print axioms GL3LLC.OddGroupDual.sum_square_eq_zero
assert_no_sorry GL3LLC.OddGroupDual.sum_square_eq_zero
#print axioms GL3LLC.OddGroupDual.trace_interchange
assert_no_sorry GL3LLC.OddGroupDual.trace_interchange
#print axioms GL3LLC.OddGroupDual.trace_interchange_average
assert_no_sorry GL3LLC.OddGroupDual.trace_interchange_average
#print axioms GL3LLC.OddGroupDual.character_ne_inverse
assert_no_sorry GL3LLC.OddGroupDual.character_ne_inverse
#print axioms GL3LLC.OddGroupDual.not_equiv_dual
assert_no_sorry GL3LLC.OddGroupDual.not_equiv_dual
#print axioms GL3LLC.OddGroupPairs.character_sum
assert_no_sorry GL3LLC.OddGroupPairs.character_sum
#print axioms GL3LLC.OddGroupPairs.eval
assert_no_sorry GL3LLC.OddGroupPairs.eval
#print axioms GL3LLC.OddGroupPairs.perm_character
assert_no_sorry GL3LLC.OddGroupPairs.perm_character
#print axioms GL3LLC.OddGroupPairs.eval_perm
assert_no_sorry GL3LLC.OddGroupPairs.eval_perm
#print axioms GL3LLC.Fourier.TamePower.odd_closure_thirteen
assert_no_sorry GL3LLC.Fourier.TamePower.odd_closure_thirteen
#print axioms GL3LLC.Fourier.TamePower.pull_injective
assert_no_sorry GL3LLC.Fourier.TamePower.pull_injective
#print axioms GL3LLC.Fourier.TamePower.local_constant_injective
assert_no_sorry GL3LLC.Fourier.TamePower.local_constant_injective
#print axioms GL3LLC.AffineEtale.Lang.torsor
assert_no_sorry GL3LLC.AffineEtale.Lang.torsor
#print axioms GL3LLC.AffineEtale.Lang.norm_value
assert_no_sorry GL3LLC.AffineEtale.Lang.norm_value
#print axioms GL3LLC.AffineEtale.Lang.character_agree
assert_no_sorry GL3LLC.AffineEtale.Lang.character_agree
#print axioms GL3LLC.AffineEtale.Lang.iterate_lang
assert_no_sorry GL3LLC.AffineEtale.Lang.iterate_lang
#print axioms GL3LLC.AffineEtale.Lang.fixed_coeff
assert_no_sorry GL3LLC.AffineEtale.Lang.fixed_coeff
#print axioms GL3LLC.GeneralIwahori.support_exponent
assert_no_sorry GL3LLC.GeneralIwahori.support_exponent
#print axioms GL3LLC.GeneralIwahori.fixed_bound
assert_no_sorry GL3LLC.GeneralIwahori.fixed_bound
#print axioms GL3LLC.GeneralIwahori.phase_equality_unit
assert_no_sorry GL3LLC.GeneralIwahori.phase_equality_unit
#print axioms GL3LLC.GeneralIwahori.phase_equality
assert_no_sorry GL3LLC.GeneralIwahori.phase_equality
#print axioms GL3LLC.GeneralIwahori.fixed_bound_three
assert_no_sorry GL3LLC.GeneralIwahori.fixed_bound_three
#print axioms GL3LLC.AffineEtale.WeilLine.of_character
assert_no_sorry GL3LLC.AffineEtale.WeilLine.of_character
#print axioms GL3LLC.AffineEtale.WeilLine.constant
assert_no_sorry GL3LLC.AffineEtale.WeilLine.constant
#print axioms GL3LLC.AffineEtale.WeilLine.mul
assert_no_sorry GL3LLC.AffineEtale.WeilLine.mul
#print axioms GL3LLC.AffineEtale.WeilLine.inv
assert_no_sorry GL3LLC.AffineEtale.WeilLine.inv
#print axioms GL3LLC.AffineEtale.WeilLine.pow
assert_no_sorry GL3LLC.AffineEtale.WeilLine.pow
#print axioms GL3LLC.AffineEtale.WeilLine.zpow
assert_no_sorry GL3LLC.AffineEtale.WeilLine.zpow
#print axioms GL3LLC.AffineEtale.WeilLine.normalize
assert_no_sorry GL3LLC.AffineEtale.WeilLine.normalize
#print axioms GL3LLC.AffineEtale.AS.value
assert_no_sorry GL3LLC.AffineEtale.AS.value
#print axioms GL3LLC.AffineEtale.AS.weilLine
assert_no_sorry GL3LLC.AffineEtale.AS.weilLine
#print axioms GL3LLC.AffineEtale.AS.trace_character
assert_no_sorry GL3LLC.AffineEtale.AS.trace_character
#print axioms GL3LLC.AffineEtale.WeilLine.specialize
assert_no_sorry GL3LLC.AffineEtale.WeilLine.specialize
#print axioms GL3LLC.Fourier.Deformation.auto_line
assert_no_sorry GL3LLC.Fourier.Deformation.auto_line
#print axioms GL3LLC.Fourier.Deformation.weil_line
assert_no_sorry GL3LLC.Fourier.Deformation.weil_line
#print axioms GL3LLC.Fourier.Deformation.determinant_specialize
assert_no_sorry GL3LLC.Fourier.Deformation.determinant_specialize
#print axioms GL3LLC.Fourier.Deformation.twist_specialize
assert_no_sorry GL3LLC.Fourier.Deformation.twist_specialize
#print axioms GL3LLC.Fourier.Deformation.match_specialize
assert_no_sorry GL3LLC.Fourier.Deformation.match_specialize
#print axioms GL3LLC.Fourier.Deformation.relative_norm_units
assert_no_sorry GL3LLC.Fourier.Deformation.relative_norm_units
#print axioms GL3LLC.Fourier.Deformation.relative_norm
assert_no_sorry GL3LLC.Fourier.Deformation.relative_norm
#print axioms GL3LLC.CubicInductionConstant.discriminantDet_eq_one_of_odd_overfield
assert_no_sorry GL3LLC.CubicInductionConstant.discriminantDet_eq_one_of_odd_overfield
#print axioms GL3LLC.CubicInductionConstant.odd_closure
assert_no_sorry GL3LLC.CubicInductionConstant.odd_closure
#print axioms GL3LLC.Fourier.TamePower.thirteen_constants
assert_no_sorry GL3LLC.Fourier.TamePower.thirteen_constants
#print axioms GL3LLC.LocalWeil.induced_one_iso_overfield
assert_no_sorry GL3LLC.LocalWeil.induced_one_iso_overfield
#print axioms GL3LLC.LocalWeil.restriction_odd
assert_no_sorry GL3LLC.LocalWeil.restriction_odd
#print axioms GL3LLC.Fourier.TamePower.restriction_thirteen
assert_no_sorry GL3LLC.Fourier.TamePower.restriction_thirteen
#print axioms GL3LLC.ArtinRankOne.odd_at_neg_one
assert_no_sorry GL3LLC.ArtinRankOne.odd_at_neg_one
#print axioms GL3LLC.Fourier.TamePower.restriction_four
assert_no_sorry GL3LLC.Fourier.TamePower.restriction_four
#print axioms GL3LLC.odd_permutation_constant
assert_no_sorry GL3LLC.odd_permutation_constant

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations, [
      ``GL3LLC.GeneralIwahori.shell_lower,
      ``GL3LLC.GeneralIwahori.shell_exact,
      ``GL3LLC.GeneralIwahori.primal,
      ``GL3LLC.GeneralIwahori.shift_unit,
      ``GL3LLC.GeneralIwahori.supercuspidal_three,
      ``GL3LLC.Fourier.Quartic.coordinate_depth,
      ``GL3LLC.Fourier.Quartic.eta_depth,
      ``GL3LLC.Fourier.Quartic.branch_of_deep_eta,
      ``GL3LLC.Fourier.Quartic.branch_two,
      ``GL3LLC.Fourier.Quartic.branch_one,
      ``GL3LLC.Fourier.Quartic.Branch.generic_translation,
      ``GL3LLC.Fourier.Quartic.Branch.equivariant,
      ``GL3LLC.Fourier.Quartic.source_branch,
      ``GL3LLC.Fourier.Quartic.Reduction.tame_one,
      ``GL3LLC.Fourier.Quartic.Reduction.tame_two,
      ``GL3LLC.Fourier.Quartic.SourceBranch.eval,
      ``GL3LLC.Fourier.Quartic.SourceBranch.translation,
      ``GL3LLC.Fourier.Quartic.SourceBranch.map,
      ``GL3LLC.Fourier.Quartic.SourceBranch.unique,
      ``GL3LLC.Fourier.Quartic.chart_extension,
      ``GL3LLC.Fourier.Quartic.chart_conjugation,
      ``GL3LLC.AffineEtale.card_const,
      ``GL3LLC.AffineEtale.degree_eval,
      ``GL3LLC.AffineEtale.AS.etale,
      ``GL3LLC.AffineEtale.AS.equation,
      ``GL3LLC.AffineEtale.AS.fiber_nonempty,
      ``GL3LLC.AffineEtale.AS.translate,
      ``GL3LLC.AffineEtale.AS.shift_path,
      ``GL3LLC.AffineEtale.AS.displacement_add,
      ``GL3LLC.AffineEtale.AS.displacement_path,
      ``GL3LLC.AffineEtale.AS.trace_shift,
      ``GL3LLC.Fourier.RelativeBasis.norm_map_of_basis,
      ``GL3LLC.Fourier.RelativeBasis.integralNorm_X,
      ``GL3LLC.Fourier.RelativeBasis.integralNorm_specialize,
      ``GL3LLC.CubicNormalOverfield.odd_finrank,
      ``GL3LLC.LocalWeil.points_equiv_overfield,
      ``GL3LLC.OddGroupDual.invariants_eq_bot,
      ``GL3LLC.OddGroupDual.sum_character_eq_zero,
      ``GL3LLC.OddGroupDual.sum_square_eq_zero,
      ``GL3LLC.OddGroupDual.trace_interchange,
      ``GL3LLC.OddGroupDual.trace_interchange_average,
      ``GL3LLC.OddGroupDual.character_ne_inverse,
      ``GL3LLC.OddGroupDual.not_equiv_dual,
      ``GL3LLC.OddGroupPairs.character_sum,
      ``GL3LLC.OddGroupPairs.eval,
      ``GL3LLC.OddGroupPairs.perm_character,
      ``GL3LLC.OddGroupPairs.eval_perm,
      ``GL3LLC.Fourier.TamePower.odd_closure_thirteen,
      ``GL3LLC.Fourier.TamePower.pull_injective,
      ``GL3LLC.Fourier.TamePower.local_constant_injective,
      ``GL3LLC.AffineEtale.Lang.torsor,
      ``GL3LLC.AffineEtale.Lang.norm_value,
      ``GL3LLC.AffineEtale.Lang.character_agree,
      ``GL3LLC.AffineEtale.Lang.iterate_lang,
      ``GL3LLC.AffineEtale.Lang.fixed_coeff]),
    (foundations ++ [
      ``GL3LLC.GeneralIwahori.conductor,
      ``GL3LLC.GeneralIwahori.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.GeneralIwahori.support_exponent,
      ``GL3LLC.GeneralIwahori.fixed_bound,
      ``GL3LLC.GeneralIwahori.phase_equality_unit,
      ``GL3LLC.GeneralIwahori.phase_equality,
      ``GL3LLC.GeneralIwahori.fixed_bound_three]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists], [
      ``GL3LLC.AffineEtale.WeilLine.of_character,
      ``GL3LLC.AffineEtale.WeilLine.constant,
      ``GL3LLC.AffineEtale.WeilLine.mul,
      ``GL3LLC.AffineEtale.WeilLine.inv,
      ``GL3LLC.AffineEtale.WeilLine.pow,
      ``GL3LLC.AffineEtale.WeilLine.zpow,
      ``GL3LLC.AffineEtale.WeilLine.normalize,
      ``GL3LLC.AffineEtale.AS.value,
      ``GL3LLC.AffineEtale.AS.weilLine,
      ``GL3LLC.AffineEtale.AS.trace_character]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists], [
      ``GL3LLC.AffineEtale.WeilLine.specialize]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Deformation.auto_line]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.weil_line]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.determinant_specialize]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.twist_specialize,
      ``GL3LLC.Fourier.Deformation.match_specialize]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Deformation.relative_norm_units,
      ``GL3LLC.Fourier.Deformation.relative_norm]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer], [
      ``GL3LLC.CubicInductionConstant.discriminantDet_eq_one_of_odd_overfield]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer], [
      ``GL3LLC.CubicInductionConstant.odd_closure,
      ``GL3LLC.Fourier.TamePower.thirteen_constants]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.LocalWeil.induced_one_iso_overfield]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection], [
      ``GL3LLC.LocalWeil.restriction_odd,
      ``GL3LLC.Fourier.TamePower.restriction_thirteen]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity], [
      ``GL3LLC.ArtinRankOne.odd_at_neg_one]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection], [
      ``GL3LLC.Fourier.TamePower.restriction_four]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum], [
      ``GL3LLC.odd_permutation_constant])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.AffineEtale.Lang.Data.lang
assert_no_sorry GL3LLC.AffineEtale.Lang.Data.lang
#print axioms GL3LLC.AffineEtale.Lang.Data.ratio
assert_no_sorry GL3LLC.AffineEtale.Lang.Data.ratio
#print axioms GL3LLC.AffineEtale.Lang.Data.translate
assert_no_sorry GL3LLC.AffineEtale.Lang.Data.translate
#print axioms GL3LLC.AffineEtale.Lang.Data.ratio_path
assert_no_sorry GL3LLC.AffineEtale.Lang.Data.ratio_path
#print axioms GL3LLC.AffineEtale.Lang.Data.delta_mul
assert_no_sorry GL3LLC.AffineEtale.Lang.Data.delta_mul
#print axioms GL3LLC.AffineEtale.Lang.Data.delta_path
assert_no_sorry GL3LLC.AffineEtale.Lang.Data.delta_path
#print axioms GL3LLC.AffineEtale.Lang.Data.delta_frobenius
assert_no_sorry GL3LLC.AffineEtale.Lang.Data.delta_frobenius
#print axioms GL3LLC.AffineEtale.ASW.constW_injective
assert_no_sorry GL3LLC.AffineEtale.ASW.constW_injective
#print axioms GL3LLC.AffineEtale.ASW.traceSum_sub
assert_no_sorry GL3LLC.AffineEtale.ASW.traceSum_sub
#print axioms GL3LLC.AffineEtale.ASW.fixed
assert_no_sorry GL3LLC.AffineEtale.ASW.fixed
#print axioms GL3LLC.AffineEtale.ASW.finite_frob
assert_no_sorry GL3LLC.AffineEtale.ASW.finite_frob
#print axioms GL3LLC.AffineEtale.ASW.trace_spec
assert_no_sorry GL3LLC.AffineEtale.ASW.trace_spec
#print axioms GL3LLC.AffineEtale.ASW.trace_unique
assert_no_sorry GL3LLC.AffineEtale.ASW.trace_unique
#print axioms GL3LLC.AffineEtale.ASW.additive_neg
assert_no_sorry GL3LLC.AffineEtale.ASW.additive_neg
#print axioms GL3LLC.AffineEtale.ASW.torsor
assert_no_sorry GL3LLC.AffineEtale.ASW.torsor
#print axioms GL3LLC.AffineEtale.ASW.Solution.coord_injective
assert_no_sorry GL3LLC.AffineEtale.ASW.Solution.coord_injective
#print axioms GL3LLC.AffineEtale.ASW.Solution.exists_delta
assert_no_sorry GL3LLC.AffineEtale.ASW.Solution.exists_delta
#print axioms GL3LLC.AffineEtale.ASW.Solution.delta_add
assert_no_sorry GL3LLC.AffineEtale.ASW.Solution.delta_add
#print axioms GL3LLC.AffineEtale.ASW.Solution.delta_path
assert_no_sorry GL3LLC.AffineEtale.ASW.Solution.delta_path
#print axioms GL3LLC.AffineEtale.ASW.Solution.delta_frobenius
assert_no_sorry GL3LLC.AffineEtale.ASW.Solution.delta_frobenius
#print axioms GL3LLC.Fourier.split_family_unit
assert_no_sorry GL3LLC.Fourier.split_family_unit
#print axioms GL3LLC.Fourier.baseChange_image
assert_no_sorry GL3LLC.Fourier.baseChange_image
#print axioms GL3LLC.Fourier.relativeLift_map
assert_no_sorry GL3LLC.Fourier.relativeLift_map
#print axioms GL3LLC.Fourier.relativeLift_red
assert_no_sorry GL3LLC.Fourier.relativeLift_red
#print axioms GL3LLC.Fourier.relativeLift_order
assert_no_sorry GL3LLC.Fourier.relativeLift_order
#print axioms GL3LLC.Fourier.relativeLift_unit
assert_no_sorry GL3LLC.Fourier.relativeLift_unit
#print axioms GL3LLC.Fourier.ghost_map
assert_no_sorry GL3LLC.Fourier.ghost_map
#print axioms GL3LLC.Fourier.relative_ghost
assert_no_sorry GL3LLC.Fourier.relative_ghost
#print axioms GL3LLC.Fourier.relative_as
assert_no_sorry GL3LLC.Fourier.relative_as
#print axioms GL3LLC.Fourier.laurent_tame_ext
assert_no_sorry GL3LLC.Fourier.laurent_tame_ext
#print axioms GL3LLC.AffineEtale.Lang.Data.line_value
assert_no_sorry GL3LLC.AffineEtale.Lang.Data.line_value
#print axioms GL3LLC.AffineEtale.Lang.principal_evaluation
assert_no_sorry GL3LLC.AffineEtale.Lang.principal_evaluation
#print axioms GL3LLC.AffineEtale.ASW.weilLine
assert_no_sorry GL3LLC.AffineEtale.ASW.weilLine
#print axioms GL3LLC.AffineEtale.ASW.Solution.line_value
assert_no_sorry GL3LLC.AffineEtale.ASW.Solution.line_value
#print axioms GL3LLC.Fourier.constant_evaluation
assert_no_sorry GL3LLC.Fourier.constant_evaluation
#print axioms GL3LLC.Fourier.as_evaluation
assert_no_sorry GL3LLC.Fourier.as_evaluation
#print axioms GL3LLC.WittPolar.character_residue
assert_no_sorry GL3LLC.WittPolar.character_residue
#print axioms GL3LLC.Fourier.witt_evaluation
assert_no_sorry GL3LLC.Fourier.witt_evaluation
#print axioms GL3LLC.Fourier.Deformation.inducing_evaluation
assert_no_sorry GL3LLC.Fourier.Deformation.inducing_evaluation
#print axioms GL3LLC.Fourier.quadratic_laurent
assert_no_sorry GL3LLC.Fourier.quadratic_laurent
#print axioms GL3LLC.Fourier.quadratic_baseChange
assert_no_sorry GL3LLC.Fourier.quadratic_baseChange
#print axioms GL3LLC.Fourier.relative_quadratic
assert_no_sorry GL3LLC.Fourier.relative_quadratic
#print axioms GL3LLC.Fourier.Deformation.theta_evaluation
assert_no_sorry GL3LLC.Fourier.Deformation.theta_evaluation
#print axioms GL3LLC.Fourier.Deformation.relative_kummer
assert_no_sorry GL3LLC.Fourier.Deformation.relative_kummer
#print axioms GL3LLC.Fourier.Deformation.xi_evaluation
assert_no_sorry GL3LLC.Fourier.Deformation.xi_evaluation
#print axioms GL3LLC.Fourier.Deformation.theta_line
assert_no_sorry GL3LLC.Fourier.Deformation.theta_line
#print axioms GL3LLC.Fourier.Deformation.automorphic_line
assert_no_sorry GL3LLC.Fourier.Deformation.automorphic_line
#print axioms GL3LLC.Fourier.Deformation.match_of_determinant_lines
assert_no_sorry GL3LLC.Fourier.Deformation.match_of_determinant_lines

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations, [
      ``GL3LLC.AffineEtale.Lang.Data.lang,
      ``GL3LLC.AffineEtale.Lang.Data.ratio,
      ``GL3LLC.AffineEtale.Lang.Data.translate,
      ``GL3LLC.AffineEtale.Lang.Data.ratio_path,
      ``GL3LLC.AffineEtale.Lang.Data.delta_mul,
      ``GL3LLC.AffineEtale.Lang.Data.delta_path,
      ``GL3LLC.AffineEtale.Lang.Data.delta_frobenius,
      ``GL3LLC.AffineEtale.ASW.constW_injective,
      ``GL3LLC.AffineEtale.ASW.traceSum_sub,
      ``GL3LLC.AffineEtale.ASW.fixed,
      ``GL3LLC.AffineEtale.ASW.finite_frob,
      ``GL3LLC.AffineEtale.ASW.trace_spec,
      ``GL3LLC.AffineEtale.ASW.trace_unique,
      ``GL3LLC.AffineEtale.ASW.additive_neg,
      ``GL3LLC.AffineEtale.ASW.torsor,
      ``GL3LLC.AffineEtale.ASW.Solution.coord_injective,
      ``GL3LLC.AffineEtale.ASW.Solution.exists_delta,
      ``GL3LLC.AffineEtale.ASW.Solution.delta_add,
      ``GL3LLC.AffineEtale.ASW.Solution.delta_path,
      ``GL3LLC.AffineEtale.ASW.Solution.delta_frobenius,
      ``GL3LLC.Fourier.split_family_unit,
      ``GL3LLC.Fourier.baseChange_image,
      ``GL3LLC.Fourier.relativeLift_map,
      ``GL3LLC.Fourier.relativeLift_red,
      ``GL3LLC.Fourier.relativeLift_order,
      ``GL3LLC.Fourier.relativeLift_unit,
      ``GL3LLC.Fourier.ghost_map,
      ``GL3LLC.Fourier.relative_ghost,
      ``GL3LLC.Fourier.relative_as,
      ``GL3LLC.Fourier.laurent_tame_ext]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists], [
      ``GL3LLC.AffineEtale.Lang.Data.line_value,
      ``GL3LLC.AffineEtale.Lang.principal_evaluation,
      ``GL3LLC.AffineEtale.ASW.weilLine,
      ``GL3LLC.AffineEtale.ASW.Solution.line_value,
      ``GL3LLC.Fourier.constant_evaluation,
      ``GL3LLC.Fourier.as_evaluation]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue], [
      ``GL3LLC.WittPolar.character_residue]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue], [
      ``GL3LLC.Fourier.witt_evaluation,
      ``GL3LLC.Fourier.Deformation.inducing_evaluation]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter], [
      ``GL3LLC.Fourier.quadratic_laurent,
      ``GL3LLC.Fourier.quadratic_baseChange,
      ``GL3LLC.Fourier.relative_quadratic]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Deformation.theta_evaluation]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Deformation.relative_kummer]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue], [
      ``GL3LLC.Fourier.Deformation.xi_evaluation,
      ``GL3LLC.Fourier.Deformation.theta_line,
      ``GL3LLC.Fourier.Deformation.automorphic_line]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.match_of_determinant_lines])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.AffineEtale.Fiber.down_injective
assert_no_sorry GL3LLC.AffineEtale.Fiber.down_injective
#print axioms GL3LLC.AffineEtale.Fiber.down_incl
assert_no_sorry GL3LLC.AffineEtale.Fiber.down_incl
#print axioms GL3LLC.AffineEtale.Fiber.down_comp
assert_no_sorry GL3LLC.AffineEtale.Fiber.down_comp
#print axioms GL3LLC.AffineEtale.Path.down_lift
assert_no_sorry GL3LLC.AffineEtale.Path.down_lift
#print axioms GL3LLC.AffineEtale.Path.lift_symm
assert_no_sorry GL3LLC.AffineEtale.Path.lift_symm
#print axioms GL3LLC.AffineEtale.Path.lift_trans
assert_no_sorry GL3LLC.AffineEtale.Path.lift_trans
#print axioms GL3LLC.AffineEtale.Path.over_down
assert_no_sorry GL3LLC.AffineEtale.Path.over_down
#print axioms GL3LLC.AffineEtale.Path.over_tautological
assert_no_sorry GL3LLC.AffineEtale.Path.over_tautological
#print axioms GL3LLC.AffineEtale.Path.lift_over
assert_no_sorry GL3LLC.AffineEtale.Path.lift_over
#print axioms GL3LLC.AffineEtale.Path.over_lift
assert_no_sorry GL3LLC.AffineEtale.Path.over_lift
#print axioms GL3LLC.AffineEtale.Loop.restrict_injective
assert_no_sorry GL3LLC.AffineEtale.Loop.restrict_injective
#print axioms GL3LLC.AffineEtale.Loop.mem_restrict_range
assert_no_sorry GL3LLC.AffineEtale.Loop.mem_restrict_range
#print axioms GL3LLC.AffineEtale.rationalLift_fixed
assert_no_sorry GL3LLC.AffineEtale.rationalLift_fixed
#print axioms GL3LLC.AffineEtale.lift_galois
assert_no_sorry GL3LLC.AffineEtale.lift_galois
#print axioms GL3LLC.AffineEtale.lift_frobenius
assert_no_sorry GL3LLC.AffineEtale.lift_frobenius
#print axioms GL3LLC.AffineEtale.lift_galoisPath
assert_no_sorry GL3LLC.AffineEtale.lift_galoisPath
#print axioms GL3LLC.AffineEtale.lift_fixedGalois
assert_no_sorry GL3LLC.AffineEtale.lift_fixedGalois
#print axioms GL3LLC.AffineEtale.Corestriction.follow_trans
assert_no_sorry GL3LLC.AffineEtale.Corestriction.follow_trans
#print axioms GL3LLC.AffineEtale.Corestriction.follow_fixed
assert_no_sorry GL3LLC.AffineEtale.Corestriction.follow_fixed
#print axioms GL3LLC.AffineEtale.Corestriction.continuous_follow
assert_no_sorry GL3LLC.AffineEtale.Corestriction.continuous_follow
#print axioms GL3LLC.AffineEtale.Corestriction.weight_eq
assert_no_sorry GL3LLC.AffineEtale.Corestriction.weight_eq
#print axioms GL3LLC.AffineEtale.Corestriction.weight_trans
assert_no_sorry GL3LLC.AffineEtale.Corestriction.weight_trans
#print axioms GL3LLC.AffineEtale.Corestriction.weight_symm
assert_no_sorry GL3LLC.AffineEtale.Corestriction.weight_symm
#print axioms GL3LLC.AffineEtale.Corestriction.period_pos
assert_no_sorry GL3LLC.AffineEtale.Corestriction.period_pos
#print axioms GL3LLC.AffineEtale.Corestriction.period_fixed
assert_no_sorry GL3LLC.AffineEtale.Corestriction.period_fixed
#print axioms GL3LLC.AffineEtale.Corestriction.cycle_bijective
assert_no_sorry GL3LLC.AffineEtale.Corestriction.cycle_bijective
#print axioms GL3LLC.AffineEtale.Corestriction.follow_pow
assert_no_sorry GL3LLC.AffineEtale.Corestriction.follow_pow
#print axioms GL3LLC.AffineEtale.Character.corestrict_apply
assert_no_sorry GL3LLC.AffineEtale.Character.corestrict_apply
#print axioms GL3LLC.AffineEtale.Character.corestrict_transport
assert_no_sorry GL3LLC.AffineEtale.Character.corestrict_transport
#print axioms GL3LLC.AffineEtale.Character.corestrict_independent
assert_no_sorry GL3LLC.AffineEtale.Character.corestrict_independent
#print axioms GL3LLC.AffineEtale.Character.corestrict_galois
assert_no_sorry GL3LLC.AffineEtale.Character.corestrict_galois
#print axioms GL3LLC.AffineEtale.Character.corestrict_galois_split
assert_no_sorry GL3LLC.AffineEtale.Character.corestrict_galois_split
#print axioms GL3LLC.AffineEtale.Character.corestrict_cycles
assert_no_sorry GL3LLC.AffineEtale.Character.corestrict_cycles
#print axioms GL3LLC.AffineEtale.Character.corestrict_galois_cycles
assert_no_sorry GL3LLC.AffineEtale.Character.corestrict_galois_cycles
#print axioms GL3LLC.LaurentEmbedding.embed_comp
assert_no_sorry GL3LLC.LaurentEmbedding.embed_comp
#print axioms GL3LLC.LaurentEmbedding.change_uniformizer
assert_no_sorry GL3LLC.LaurentEmbedding.change_uniformizer
#print axioms GL3LLC.RankThree.prescribed_coefficient
assert_no_sorry GL3LLC.RankThree.prescribed_coefficient
#print axioms GL3LLC.Fourier.prime_to_three_separable
assert_no_sorry GL3LLC.Fourier.prime_to_three_separable
#print axioms GL3LLC.Fourier.tame_norm_phase
assert_no_sorry GL3LLC.Fourier.tame_norm_phase
#print axioms GL3LLC.Fourier.adapted_field_phase
assert_no_sorry GL3LLC.Fourier.adapted_field_phase
#print axioms GL3LLC.Fourier.TamePower.trace_commute
assert_no_sorry GL3LLC.Fourier.TamePower.trace_commute
#print axioms GL3LLC.Fourier.TamePower.beta_order
assert_no_sorry GL3LLC.Fourier.TamePower.beta_order
#print axioms GL3LLC.Fourier.TamePower.unit_rule
assert_no_sorry GL3LLC.Fourier.TamePower.unit_rule
#print axioms GL3LLC.Fourier.TamePower.exists_critical_power
assert_no_sorry GL3LLC.Fourier.TamePower.exists_critical_power
#print axioms GL3LLC.Fourier.TamePower.commutes_of_power
assert_no_sorry GL3LLC.Fourier.TamePower.commutes_of_power
#print axioms GL3LLC.Fourier.TamePower.exists_square
assert_no_sorry GL3LLC.Fourier.TamePower.exists_square
#print axioms GL3LLC.Fourier.TamePower.exists_commuting
assert_no_sorry GL3LLC.Fourier.TamePower.exists_commuting
#print axioms GL3LLC.Fourier.TamePower.scalar_pull
assert_no_sorry GL3LLC.Fourier.TamePower.scalar_pull
#print axioms GL3LLC.Fourier.MatrixTransfer.norm_trace_square
assert_no_sorry GL3LLC.Fourier.MatrixTransfer.norm_trace_square
#print axioms GL3LLC.Fourier.MatrixTransfer.norm_mul
assert_no_sorry GL3LLC.Fourier.MatrixTransfer.norm_mul
#print axioms GL3LLC.Fourier.MatrixTransfer.phase
assert_no_sorry GL3LLC.Fourier.MatrixTransfer.phase
#print axioms GL3LLC.Fourier.MatrixTransfer.G_square
assert_no_sorry GL3LLC.Fourier.MatrixTransfer.G_square
#print axioms GL3LLC.Fourier.MatrixTransfer.order_of_ord
assert_no_sorry GL3LLC.Fourier.MatrixTransfer.order_of_ord
#print axioms GL3LLC.Fourier.MatrixTransfer.ord_embed
assert_no_sorry GL3LLC.Fourier.MatrixTransfer.ord_embed
#print axioms GL3LLC.Fourier.MatrixTransfer.gauss_fourth
assert_no_sorry GL3LLC.Fourier.MatrixTransfer.gauss_fourth
#print axioms GL3LLC.Fourier.MatrixTransfer.gauss_odd
assert_no_sorry GL3LLC.Fourier.MatrixTransfer.gauss_odd
#print axioms GL3LLC.RankThree.det_of_weighted_twists
assert_no_sorry GL3LLC.RankThree.det_of_weighted_twists
#print axioms GL3LLC.RankThree.match_of_weighted_twists
assert_no_sorry GL3LLC.RankThree.match_of_weighted_twists
#print axioms GL3LLC.Fourier.tame_adapted
assert_no_sorry GL3LLC.Fourier.tame_adapted
#print axioms GL3LLC.Fourier.exists_tame_adapted
assert_no_sorry GL3LLC.Fourier.exists_tame_adapted
#print axioms GL3LLC.Fourier.TamePower.adapted_of_rule
assert_no_sorry GL3LLC.Fourier.TamePower.adapted_of_rule
#print axioms GL3LLC.Fourier.TamePower.adapted
assert_no_sorry GL3LLC.Fourier.TamePower.adapted
#print axioms GL3LLC.Fourier.matrix_transfer
assert_no_sorry GL3LLC.Fourier.matrix_transfer
#print axioms GL3LLC.Fourier.tame_descent
assert_no_sorry GL3LLC.Fourier.tame_descent
#print axioms GL3LLC.Fourier.TamePower.determinant_pull
assert_no_sorry GL3LLC.Fourier.TamePower.determinant_pull
#print axioms GL3LLC.Fourier.TamePower.upper_epsilon
assert_no_sorry GL3LLC.Fourier.TamePower.upper_epsilon
#print axioms GL3LLC.Fourier.Deformation.scalar_parameter
assert_no_sorry GL3LLC.Fourier.Deformation.scalar_parameter
#print axioms GL3LLC.Fourier.Deformation.weighted_line
assert_no_sorry GL3LLC.Fourier.Deformation.weighted_line
#print axioms GL3LLC.Fourier.Deformation.weighted_specialize
assert_no_sorry GL3LLC.Fourier.Deformation.weighted_specialize
#print axioms GL3LLC.Fourier.Deformation.model_swan
assert_no_sorry GL3LLC.Fourier.Deformation.model_swan
#print axioms GL3LLC.Fourier.Deformation.match_of_second_line
assert_no_sorry GL3LLC.Fourier.Deformation.match_of_second_line

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations, [
      ``GL3LLC.AffineEtale.Fiber.down_injective,
      ``GL3LLC.AffineEtale.Fiber.down_incl,
      ``GL3LLC.AffineEtale.Fiber.down_comp,
      ``GL3LLC.AffineEtale.Path.down_lift,
      ``GL3LLC.AffineEtale.Path.lift_symm,
      ``GL3LLC.AffineEtale.Path.lift_trans,
      ``GL3LLC.AffineEtale.Path.over_down,
      ``GL3LLC.AffineEtale.Path.over_tautological,
      ``GL3LLC.AffineEtale.Path.lift_over,
      ``GL3LLC.AffineEtale.Path.over_lift,
      ``GL3LLC.AffineEtale.Loop.restrict_injective,
      ``GL3LLC.AffineEtale.Loop.mem_restrict_range,
      ``GL3LLC.AffineEtale.rationalLift_fixed,
      ``GL3LLC.AffineEtale.lift_galois,
      ``GL3LLC.AffineEtale.lift_frobenius,
      ``GL3LLC.AffineEtale.lift_galoisPath,
      ``GL3LLC.AffineEtale.lift_fixedGalois,
      ``GL3LLC.AffineEtale.Corestriction.follow_trans,
      ``GL3LLC.AffineEtale.Corestriction.follow_fixed,
      ``GL3LLC.AffineEtale.Corestriction.continuous_follow,
      ``GL3LLC.AffineEtale.Corestriction.weight_eq,
      ``GL3LLC.AffineEtale.Corestriction.weight_trans,
      ``GL3LLC.AffineEtale.Corestriction.weight_symm,
      ``GL3LLC.AffineEtale.Corestriction.period_pos,
      ``GL3LLC.AffineEtale.Corestriction.period_fixed,
      ``GL3LLC.AffineEtale.Corestriction.cycle_bijective,
      ``GL3LLC.AffineEtale.Corestriction.follow_pow,
      ``GL3LLC.AffineEtale.Character.corestrict_apply,
      ``GL3LLC.AffineEtale.Character.corestrict_transport,
      ``GL3LLC.AffineEtale.Character.corestrict_independent,
      ``GL3LLC.AffineEtale.Character.corestrict_galois,
      ``GL3LLC.AffineEtale.Character.corestrict_galois_split,
      ``GL3LLC.AffineEtale.Character.corestrict_cycles,
      ``GL3LLC.AffineEtale.Character.corestrict_galois_cycles,
      ``GL3LLC.LaurentEmbedding.embed_comp,
      ``GL3LLC.LaurentEmbedding.change_uniformizer,
      ``GL3LLC.RankThree.prescribed_coefficient,
      ``GL3LLC.Fourier.prime_to_three_separable,
      ``GL3LLC.Fourier.tame_norm_phase,
      ``GL3LLC.Fourier.adapted_field_phase,
      ``GL3LLC.Fourier.TamePower.trace_commute,
      ``GL3LLC.Fourier.TamePower.beta_order,
      ``GL3LLC.Fourier.TamePower.unit_rule,
      ``GL3LLC.Fourier.TamePower.exists_critical_power,
      ``GL3LLC.Fourier.TamePower.commutes_of_power,
      ``GL3LLC.Fourier.TamePower.exists_square,
      ``GL3LLC.Fourier.TamePower.exists_commuting,
      ``GL3LLC.Fourier.TamePower.scalar_pull,
      ``GL3LLC.Fourier.MatrixTransfer.norm_trace_square,
      ``GL3LLC.Fourier.MatrixTransfer.norm_mul,
      ``GL3LLC.Fourier.MatrixTransfer.phase,
      ``GL3LLC.Fourier.MatrixTransfer.G_square,
      ``GL3LLC.Fourier.MatrixTransfer.order_of_ord,
      ``GL3LLC.Fourier.MatrixTransfer.ord_embed,
      ``GL3LLC.Fourier.MatrixTransfer.gauss_fourth,
      ``GL3LLC.Fourier.MatrixTransfer.gauss_odd]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data], [
      ``GL3LLC.RankThree.det_of_weighted_twists,
      ``GL3LLC.RankThree.match_of_weighted_twists]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.Fourier.tame_adapted,
      ``GL3LLC.Fourier.exists_tame_adapted,
      ``GL3LLC.Fourier.TamePower.adapted_of_rule,
      ``GL3LLC.Fourier.TamePower.adapted]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.matrix_transfer]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.tame_descent]),
    (foundations ++ [
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.Fourier.TamePower.determinant_pull]),
    (foundations ++ [
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.TamePower.upper_epsilon]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue], [
      ``GL3LLC.Fourier.Deformation.scalar_parameter]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.weighted_line]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.weighted_specialize]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Deformation.model_swan]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.match_of_second_line])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.Fourier.Geometry.Piece.rank_line
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.rank_line
#print axioms GL3LLC.Fourier.Geometry.Piece.rank_tensor
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.rank_tensor
#print axioms GL3LLC.Fourier.Geometry.Germ.rank_tensor
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.rank_tensor
#print axioms GL3LLC.Fourier.Geometry.Germ.tr_tensor
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.tr_tensor
#print axioms GL3LLC.Fourier.Geometry.Piece.ram_line
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.ram_line
#print axioms GL3LLC.Fourier.Geometry.Piece.ram_tensor_tame
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.ram_tensor_tame
#print axioms GL3LLC.Fourier.Geometry.Piece.ram_tensor_high
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.ram_tensor_high
#print axioms GL3LLC.Fourier.Geometry.Germ.ram_tensor_tame
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.ram_tensor_tame
#print axioms GL3LLC.Fourier.Geometry.Piece.ft_spec
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.ft_spec
#print axioms GL3LLC.Fourier.Geometry.Piece.fromZero_spec
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.fromZero_spec
#print axioms GL3LLC.Fourier.Geometry.Germ.zero_spec
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.zero_spec
#print axioms GL3LLC.Fourier.Geometry.Piece.fromZero_det
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.fromZero_det
#print axioms GL3LLC.Fourier.Geometry.Germ.symbol_cons
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.symbol_cons
#print axioms GL3LLC.Fourier.Geometry.Germ.rank_cons
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.rank_cons
#print axioms GL3LLC.Fourier.Geometry.Germ.tr_one
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.tr_one
#print axioms GL3LLC.Fourier.Geometry.kernel_sw
assert_no_sorry GL3LLC.Fourier.Geometry.kernel_sw
#print axioms GL3LLC.Fourier.Geometry.mem_congruence
assert_no_sorry GL3LLC.Fourier.Geometry.mem_congruence
#print axioms GL3LLC.Fourier.Geometry.reduce_one_iff
assert_no_sorry GL3LLC.Fourier.Geometry.reduce_one_iff
#print axioms GL3LLC.Fourier.Geometry.reduce_eq_iff
assert_no_sorry GL3LLC.Fourier.Geometry.reduce_eq_iff
#print axioms GL3LLC.Fourier.Geometry.reduce_ext
assert_no_sorry GL3LLC.Fourier.Geometry.reduce_ext
#print axioms GL3LLC.Fourier.Geometry.locallyConstant_reduce
assert_no_sorry GL3LLC.Fourier.Geometry.locallyConstant_reduce
#print axioms GL3LLC.Fourier.Geometry.continuous_reduce
assert_no_sorry GL3LLC.Fourier.Geometry.continuous_reduce
#print axioms GL3LLC.Fourier.Geometry.reductions_injective
assert_no_sorry GL3LLC.Fourier.Geometry.reductions_injective
#print axioms GL3LLC.Fourier.polarCoordinate_zero
assert_no_sorry GL3LLC.Fourier.polarCoordinate_zero
#print axioms GL3LLC.Fourier.polarCoordinate_eval
assert_no_sorry GL3LLC.Fourier.polarCoordinate_eval
#print axioms GL3LLC.Fourier.polarExtension_zero
assert_no_sorry GL3LLC.Fourier.polarExtension_zero
#print axioms GL3LLC.Fourier.polarExtension_eval
assert_no_sorry GL3LLC.Fourier.polarExtension_eval
#print axioms GL3LLC.Fourier.exists_polarExtension
assert_no_sorry GL3LLC.Fourier.exists_polarExtension
#print axioms GL3LLC.Fourier.polarKernel_map
assert_no_sorry GL3LLC.Fourier.polarKernel_map
#print axioms GL3LLC.Fourier.polarKernel_zero
assert_no_sorry GL3LLC.Fourier.polarKernel_zero
#print axioms GL3LLC.Fourier.polarKernel_infinity
assert_no_sorry GL3LLC.Fourier.polarKernel_infinity
#print axioms GL3LLC.Fourier.polarGerm_vanishing
assert_no_sorry GL3LLC.Fourier.polarGerm_vanishing
#print axioms GL3LLC.Fourier.polarGerm_map
assert_no_sorry GL3LLC.Fourier.polarGerm_map
#print axioms GL3LLC.Fourier.polarSolution_spec
assert_no_sorry GL3LLC.Fourier.polarSolution_spec
#print axioms GL3LLC.Fourier.polarSolution_map
assert_no_sorry GL3LLC.Fourier.polarSolution_map
#print axioms GL3LLC.AffineEtale.WeilLine.freeze_coeff
assert_no_sorry GL3LLC.AffineEtale.WeilLine.freeze_coeff
#print axioms GL3LLC.Fourier.Geometry.Germ.ram_cons
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.ram_cons
#print axioms GL3LLC.Fourier.Geometry.Line.mul_value
assert_no_sorry GL3LLC.Fourier.Geometry.Line.mul_value
#print axioms GL3LLC.Fourier.Geometry.Sheaf.expand_rank
assert_no_sorry GL3LLC.Fourier.Geometry.Sheaf.expand_rank
#print axioms GL3LLC.Fourier.Geometry.Line.value_freezeAt
assert_no_sorry GL3LLC.Fourier.Geometry.Line.value_freezeAt
#print axioms GL3LLC.Fourier.Geometry.Line.realizes_freezeAt
assert_no_sorry GL3LLC.Fourier.Geometry.Line.realizes_freezeAt
#print axioms GL3LLC.Fourier.Geometry.Line.realizes_freeze
assert_no_sorry GL3LLC.Fourier.Geometry.Line.realizes_freeze
#print axioms GL3LLC.Fourier.Geometry.Sheaf.expand_tensor
assert_no_sorry GL3LLC.Fourier.Geometry.Sheaf.expand_tensor
#print axioms GL3LLC.Fourier.Geometry.compact_family
assert_no_sorry GL3LLC.Fourier.Geometry.compact_family
#print axioms GL3LLC.Fourier.Geometry.directImage_finrank
assert_no_sorry GL3LLC.Fourier.Geometry.directImage_finrank
#print axioms GL3LLC.Fourier.Geometry.directImage_eq_input
assert_no_sorry GL3LLC.Fourier.Geometry.directImage_eq_input
#print axioms GL3LLC.Fourier.Geometry.tame_directImage
assert_no_sorry GL3LLC.Fourier.Geometry.tame_directImage
#print axioms GL3LLC.Fourier.tame_induced_summands
assert_no_sorry GL3LLC.Fourier.tame_induced_summands
#print axioms GL3LLC.Fourier.Geometry.reductions_line
assert_no_sorry GL3LLC.Fourier.Geometry.reductions_line
#print axioms GL3LLC.AffineEtale.WeilLine.freeze
assert_no_sorry GL3LLC.AffineEtale.WeilLine.freeze
#print axioms GL3LLC.AffineEtale.WeilLine.cancel_section
assert_no_sorry GL3LLC.AffineEtale.WeilLine.cancel_section
#print axioms GL3LLC.Fourier.Geometry.asw_galois
assert_no_sorry GL3LLC.Fourier.Geometry.asw_galois
#print axioms GL3LLC.Fourier.Geometry.torus_witt_line
assert_no_sorry GL3LLC.Fourier.Geometry.torus_witt_line
#print axioms GL3LLC.Fourier.Geometry.polynomial_witt_zero
assert_no_sorry GL3LLC.Fourier.Geometry.polynomial_witt_zero
#print axioms GL3LLC.Fourier.Geometry.polynomial_witt_line
assert_no_sorry GL3LLC.Fourier.Geometry.polynomial_witt_line
#print axioms GL3LLC.Fourier.Geometry.polar_line
assert_no_sorry GL3LLC.Fourier.Geometry.polar_line
#print axioms GL3LLC.Fourier.Geometry.extension_line
assert_no_sorry GL3LLC.Fourier.Geometry.extension_line
#print axioms GL3LLC.Fourier.Geometry.source_line
assert_no_sorry GL3LLC.Fourier.Geometry.source_line
#print axioms GL3LLC.Fourier.Geometry.source_spec
assert_no_sorry GL3LLC.Fourier.Geometry.source_spec
#print axioms GL3LLC.Fourier.Geometry.source_family
assert_no_sorry GL3LLC.Fourier.Geometry.source_family
#print axioms GL3LLC.Fourier.deformation_comparison_of_second_line
assert_no_sorry GL3LLC.Fourier.deformation_comparison_of_second_line
#print axioms GL3LLC.Fourier.Deformation.match_of_reductions
assert_no_sorry GL3LLC.Fourier.Deformation.match_of_reductions
#print axioms GL3LLC.Fourier.large_comparison
assert_no_sorry GL3LLC.Fourier.large_comparison
#print axioms GL3LLC.Fourier.upper_of_critical
assert_no_sorry GL3LLC.Fourier.upper_of_critical
#print axioms GL3LLC.Fourier.comparison_reduction
assert_no_sorry GL3LLC.Fourier.comparison_reduction
#print axioms GL3LLC.Fourier.comparison_of_second_line
assert_no_sorry GL3LLC.Fourier.comparison_of_second_line
#print axioms GL3LLC.Fourier.tame_induced_swan
assert_no_sorry GL3LLC.Fourier.tame_induced_swan
#print axioms GL3LLC.Fourier.summands_of_finite_twist
assert_no_sorry GL3LLC.Fourier.summands_of_finite_twist
#print axioms GL3LLC.Fourier.gaussian_degree
assert_no_sorry GL3LLC.Fourier.gaussian_degree
#print axioms GL3LLC.Fourier.Q_degree
assert_no_sorry GL3LLC.Fourier.Q_degree
#print axioms GL3LLC.Fourier.inverse_Q
assert_no_sorry GL3LLC.Fourier.inverse_Q
#print axioms GL3LLC.Fourier.TamePower.quadratic_pull
assert_no_sorry GL3LLC.Fourier.TamePower.quadratic_pull
#print axioms GL3LLC.Fourier.TamePower.kummer_pull
assert_no_sorry GL3LLC.Fourier.TamePower.kummer_pull
#print axioms GL3LLC.Fourier.TamePower.character_pull
assert_no_sorry GL3LLC.Fourier.TamePower.character_pull
#print axioms GL3LLC.Fourier.TamePower.asChar_pull
assert_no_sorry GL3LLC.Fourier.TamePower.asChar_pull
#print axioms GL3LLC.Fourier.TamePower.gamma_pull
assert_no_sorry GL3LLC.Fourier.TamePower.gamma_pull
#print axioms GL3LLC.Fourier.Deformation.second_freeze
assert_no_sorry GL3LLC.Fourier.Deformation.second_freeze
#print axioms GL3LLC.Fourier.Deformation.cancel_fixed
assert_no_sorry GL3LLC.Fourier.Deformation.cancel_fixed

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.Piece.rank_line,
      ``GL3LLC.Fourier.Geometry.Piece.rank_tensor,
      ``GL3LLC.Fourier.Geometry.Germ.rank_tensor,
      ``GL3LLC.Fourier.Geometry.Germ.tr_tensor]),
    (foundations ++ [
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.Piece.ram_line]),
    (foundations ++ [
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.Piece.ram_tensor_tame,
      ``GL3LLC.Fourier.Geometry.Piece.ram_tensor_high,
      ``GL3LLC.Fourier.Geometry.Germ.ram_tensor_tame]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.Geometry.Piece.ft_spec,
      ``GL3LLC.Fourier.Geometry.Piece.fromZero_spec,
      ``GL3LLC.Fourier.Geometry.Germ.zero_spec]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.Piece.fromZero_det,
      ``GL3LLC.Fourier.Geometry.Germ.symbol_cons]),
    (foundations, [
      ``GL3LLC.Fourier.Geometry.Germ.rank_cons,
      ``GL3LLC.Fourier.Geometry.Germ.tr_one,
      ``GL3LLC.Fourier.Geometry.kernel_sw,
      ``GL3LLC.Fourier.Geometry.mem_congruence,
      ``GL3LLC.Fourier.Geometry.reduce_one_iff,
      ``GL3LLC.Fourier.Geometry.reduce_eq_iff,
      ``GL3LLC.Fourier.Geometry.reduce_ext,
      ``GL3LLC.Fourier.Geometry.locallyConstant_reduce,
      ``GL3LLC.Fourier.Geometry.continuous_reduce,
      ``GL3LLC.Fourier.Geometry.reductions_injective,
      ``GL3LLC.Fourier.polarCoordinate_zero,
      ``GL3LLC.Fourier.polarCoordinate_eval,
      ``GL3LLC.Fourier.polarExtension_zero,
      ``GL3LLC.Fourier.polarExtension_eval,
      ``GL3LLC.Fourier.exists_polarExtension,
      ``GL3LLC.Fourier.polarKernel_map,
      ``GL3LLC.Fourier.polarKernel_zero,
      ``GL3LLC.Fourier.polarKernel_infinity,
      ``GL3LLC.Fourier.polarGerm_vanishing,
      ``GL3LLC.Fourier.polarGerm_map,
      ``GL3LLC.Fourier.polarSolution_spec,
      ``GL3LLC.Fourier.polarSolution_map,
      ``GL3LLC.AffineEtale.WeilLine.freeze_coeff]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor], [
      ``GL3LLC.Fourier.Geometry.Germ.ram_cons]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.Geometry.Line.mul_value,
      ``GL3LLC.Fourier.Geometry.Sheaf.expand_rank]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion], [
      ``GL3LLC.Fourier.Geometry.Line.value_freezeAt,
      ``GL3LLC.Fourier.Geometry.Line.realizes_freezeAt,
      ``GL3LLC.Fourier.Geometry.Line.realizes_freeze]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.Sheaf.expand_tensor]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.compact_family]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.Geometry.directImage_finrank,
      ``GL3LLC.Fourier.Geometry.directImage_eq_input]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.tame_directImage,
      ``GL3LLC.Fourier.tame_induced_summands]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists], [
      ``GL3LLC.Fourier.Geometry.reductions_line,
      ``GL3LLC.AffineEtale.WeilLine.freeze,
      ``GL3LLC.AffineEtale.WeilLine.cancel_section]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Geometry.asw_galois]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Geometry.torus_witt_line]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Geometry.polynomial_witt_zero]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Geometry.polynomial_witt_line,
      ``GL3LLC.Fourier.Geometry.polar_line]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion], [
      ``GL3LLC.Fourier.Geometry.extension_line]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.Geometry.source_line]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.source_spec]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.source_family]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.deformation_comparison_of_second_line,
      ``GL3LLC.Fourier.Deformation.match_of_reductions]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.large_comparison]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.upper_of_critical]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.comparison_reduction]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.comparison_of_second_line]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.tame_induced_swan]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.summands_of_finite_twist]),
    (foundations ++ [
      ``GL3LLC.Fourier.hasseDavenportLift], [
      ``GL3LLC.Fourier.gaussian_degree]),
    (foundations ++ [
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Q_degree]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.inverse_Q]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter], [
      ``GL3LLC.Fourier.TamePower.quadratic_pull,
      ``GL3LLC.Fourier.TamePower.kummer_pull]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt], [
      ``GL3LLC.Fourier.TamePower.character_pull]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.TamePower.asChar_pull]),
    (foundations ++ [
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.TamePower.gamma_pull]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.second_freeze,
      ``GL3LLC.Fourier.Deformation.cancel_fixed])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.Fourier.Geometry.compatible_spread
assert_no_sorry GL3LLC.Fourier.Geometry.compatible_spread
#print axioms GL3LLC.Fourier.Geometry.DetLine.value_freezeAt
assert_no_sorry GL3LLC.Fourier.Geometry.DetLine.value_freezeAt
#print axioms GL3LLC.Fourier.Geometry.DetLine.realizes_freezeAt
assert_no_sorry GL3LLC.Fourier.Geometry.DetLine.realizes_freezeAt
#print axioms GL3LLC.Fourier.Geometry.gaussian_line
assert_no_sorry GL3LLC.Fourier.Geometry.gaussian_line
#print axioms GL3LLC.Fourier.Geometry.sigma_rank
assert_no_sorry GL3LLC.Fourier.Geometry.sigma_rank
#print axioms GL3LLC.Fourier.Geometry.sigma_ram
assert_no_sorry GL3LLC.Fourier.Geometry.sigma_ram
#print axioms GL3LLC.Fourier.Geometry.normalized_source
assert_no_sorry GL3LLC.Fourier.Geometry.normalized_source
#print axioms GL3LLC.Fourier.Geometry.first_stationary
assert_no_sorry GL3LLC.Fourier.Geometry.first_stationary
#print axioms GL3LLC.Fourier.Geometry.twisted_rank
assert_no_sorry GL3LLC.Fourier.Geometry.twisted_rank
#print axioms GL3LLC.Fourier.Geometry.second_symbol
assert_no_sorry GL3LLC.Fourier.Geometry.second_symbol
#print axioms GL3LLC.Fourier.Geometry.source_high
assert_no_sorry GL3LLC.Fourier.Geometry.source_high
#print axioms GL3LLC.Fourier.Geometry.first_conductor
assert_no_sorry GL3LLC.Fourier.Geometry.first_conductor
#print axioms GL3LLC.Fourier.Geometry.first_family
assert_no_sorry GL3LLC.Fourier.Geometry.first_family
#print axioms GL3LLC.Fourier.Geometry.twisted_family
assert_no_sorry GL3LLC.Fourier.Geometry.twisted_family
#print axioms GL3LLC.Fourier.Geometry.first_determinant
assert_no_sorry GL3LLC.Fourier.Geometry.first_determinant
#print axioms GL3LLC.Fourier.Geometry.twisted_ram
assert_no_sorry GL3LLC.Fourier.Geometry.twisted_ram
#print axioms GL3LLC.Fourier.Geometry.twisted_transform
assert_no_sorry GL3LLC.Fourier.Geometry.twisted_transform
#print axioms GL3LLC.Fourier.Geometry.second_input_spec
assert_no_sorry GL3LLC.Fourier.Geometry.second_input_spec
#print axioms GL3LLC.Fourier.Geometry.second_output_spec
assert_no_sorry GL3LLC.Fourier.Geometry.second_output_spec
#print axioms GL3LLC.Fourier.Geometry.second_conductor
assert_no_sorry GL3LLC.Fourier.Geometry.second_conductor
#print axioms GL3LLC.Fourier.Geometry.second_family
assert_no_sorry GL3LLC.Fourier.Geometry.second_family
#print axioms GL3LLC.Fourier.Geometry.second_determinant
assert_no_sorry GL3LLC.Fourier.Geometry.second_determinant
#print axioms GL3LLC.Fourier.Geometry.symbol_line
assert_no_sorry GL3LLC.Fourier.Geometry.symbol_line
#print axioms GL3LLC.Fourier.Geometry.uniform_kummer
assert_no_sorry GL3LLC.Fourier.Geometry.uniform_kummer
#print axioms GL3LLC.Fourier.Geometry.Sheaf.expand_det
assert_no_sorry GL3LLC.Fourier.Geometry.Sheaf.expand_det
#print axioms GL3LLC.Fourier.Geometry.DetLine.ofLine_value
assert_no_sorry GL3LLC.Fourier.Geometry.DetLine.ofLine_value
#print axioms GL3LLC.Fourier.Geometry.DetLine.mul_value
assert_no_sorry GL3LLC.Fourier.Geometry.DetLine.mul_value
#print axioms GL3LLC.Fourier.Geometry.DetLine.inv_value
assert_no_sorry GL3LLC.Fourier.Geometry.DetLine.inv_value
#print axioms GL3LLC.Fourier.Geometry.puncture_kummer
assert_no_sorry GL3LLC.Fourier.Geometry.puncture_kummer
#print axioms GL3LLC.Fourier.Geometry.Germ.det_of_trace_powers
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.det_of_trace_powers
#print axioms GL3LLC.Fourier.Geometry.Germ.det_eq_of_powers
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.det_eq_of_powers
#print axioms GL3LLC.Fourier.Geometry.Germ.det_eq_of_tr_eq
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.det_eq_of_tr_eq
#print axioms GL3LLC.Fourier.Geometry.Germ.det_cons
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.det_cons
#print axioms GL3LLC.Fourier.Geometry.Sheaf.determinant_apply
assert_no_sorry GL3LLC.Fourier.Geometry.Sheaf.determinant_apply
#print axioms GL3LLC.AffineEtale.Character.finite_range
assert_no_sorry GL3LLC.AffineEtale.Character.finite_range
#print axioms GL3LLC.AffineEtale.Loop.compactSpace
assert_no_sorry GL3LLC.AffineEtale.Loop.compactSpace
#print axioms GL3LLC.Fourier.symbol_unramified_map
assert_no_sorry GL3LLC.Fourier.symbol_unramified_map
#print axioms GL3LLC.Fourier.Geometry.atGerm_kummer
assert_no_sorry GL3LLC.Fourier.Geometry.atGerm_kummer
#print axioms GL3LLC.Fourier.Geometry.extend_vertical
assert_no_sorry GL3LLC.Fourier.Geometry.extend_vertical
#print axioms GL3LLC.Fourier.Geometry.unramified_section
assert_no_sorry GL3LLC.Fourier.Geometry.unramified_section
#print axioms GL3LLC.Fourier.Geometry.tame_section
assert_no_sorry GL3LLC.Fourier.Geometry.tame_section
#print axioms GL3LLC.Fourier.Geometry.DetLine.symbol
assert_no_sorry GL3LLC.Fourier.Geometry.DetLine.symbol
#print axioms GL3LLC.Fourier.Geometry.remove_fixed
assert_no_sorry GL3LLC.Fourier.Geometry.remove_fixed
#print axioms GL3LLC.Fourier.Geometry.Compatible.line
assert_no_sorry GL3LLC.Fourier.Geometry.Compatible.line
#print axioms GL3LLC.Fourier.Geometry.determinant_families
assert_no_sorry GL3LLC.Fourier.Geometry.determinant_families
#print axioms GL3LLC.Fourier.Geometry.second_symbol_line
assert_no_sorry GL3LLC.Fourier.Geometry.second_symbol_line
#print axioms GL3LLC.Fourier.Geometry.Compatible.tensor
assert_no_sorry GL3LLC.Fourier.Geometry.Compatible.tensor
#print axioms GL3LLC.Fourier.Geometry.Compatible.gaussian
assert_no_sorry GL3LLC.Fourier.Geometry.Compatible.gaussian
#print axioms GL3LLC.Fourier.Geometry.Compatible.fromZero
assert_no_sorry GL3LLC.Fourier.Geometry.Compatible.fromZero
#print axioms GL3LLC.Fourier.Geometry.Compatible.det
assert_no_sorry GL3LLC.Fourier.Geometry.Compatible.det
#print axioms GL3LLC.Fourier.Geometry.Germ.no_high
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.no_high
#print axioms GL3LLC.Fourier.Geometry.Germ.ram_scalar
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.ram_scalar
#print axioms GL3LLC.Fourier.Geometry.Piece.ram_scalar
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.ram_scalar
#print axioms GL3LLC.Fourier.Geometry.Germ.symbol_scalar
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.symbol_scalar
#print axioms GL3LLC.Fourier.Geometry.Piece.zeroDet_scalar
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.zeroDet_scalar
#print axioms GL3LLC.Fourier.Geometry.Germ.det_character
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.det_character
#print axioms GL3LLC.Fourier.specialize_deformation
assert_no_sorry GL3LLC.Fourier.specialize_deformation
#print axioms GL3LLC.Fourier.unified_large_conductor_comparison
assert_no_sorry GL3LLC.Fourier.unified_large_conductor_comparison
#print axioms GL3LLC.Fourier.comparison_of_small_restriction
assert_no_sorry GL3LLC.Fourier.comparison_of_small_restriction

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion], [
      ``GL3LLC.Fourier.Geometry.compatible_spread,
      ``GL3LLC.Fourier.Geometry.DetLine.value_freezeAt,
      ``GL3LLC.Fourier.Geometry.DetLine.realizes_freezeAt]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.gaussian_line]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.sigma_rank,
      ``GL3LLC.Fourier.Geometry.sigma_ram,
      ``GL3LLC.Fourier.Geometry.normalized_source,
      ``GL3LLC.Fourier.Geometry.first_stationary,
      ``GL3LLC.Fourier.Geometry.twisted_rank,
      ``GL3LLC.Fourier.Geometry.second_symbol]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.source_high]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.first_conductor]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.first_family,
      ``GL3LLC.Fourier.Geometry.twisted_family,
      ``GL3LLC.Fourier.Geometry.first_determinant]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.twisted_ram,
      ``GL3LLC.Fourier.Geometry.twisted_transform]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.second_input_spec,
      ``GL3LLC.Fourier.Geometry.second_output_spec]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.second_conductor]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.second_family,
      ``GL3LLC.Fourier.Geometry.second_determinant]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.symbol_line]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.Geometry.uniform_kummer,
      ``GL3LLC.Fourier.Geometry.Sheaf.expand_det,
      ``GL3LLC.Fourier.Geometry.DetLine.ofLine_value,
      ``GL3LLC.Fourier.Geometry.DetLine.mul_value,
      ``GL3LLC.Fourier.Geometry.DetLine.inv_value]),
    (foundations, [
      ``GL3LLC.Fourier.Geometry.puncture_kummer,
      ``GL3LLC.Fourier.Geometry.Germ.det_of_trace_powers,
      ``GL3LLC.Fourier.Geometry.Germ.det_eq_of_powers,
      ``GL3LLC.Fourier.Geometry.Germ.det_eq_of_tr_eq,
      ``GL3LLC.Fourier.Geometry.Germ.det_cons,
      ``GL3LLC.Fourier.Geometry.Sheaf.determinant_apply,
      ``GL3LLC.AffineEtale.Character.finite_range,
      ``GL3LLC.AffineEtale.Loop.compactSpace,
      ``GL3LLC.Fourier.symbol_unramified_map]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.inclusion_exists], [
      ``GL3LLC.Fourier.Geometry.atGerm_kummer]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.Geometry.extend_vertical]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.unramified_section]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.tame_section,
      ``GL3LLC.Fourier.Geometry.DetLine.symbol]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.remove_fixed,
      ``GL3LLC.Fourier.Geometry.Compatible.line]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.determinant_families]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.second_symbol_line]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.Compatible.tensor]),
    (foundations ++ [
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.Compatible.gaussian]),
    (foundations ++ [
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists], [
      ``GL3LLC.Fourier.Geometry.Compatible.fromZero]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists], [
      ``GL3LLC.Fourier.Geometry.Compatible.det]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.Geometry.Germ.no_high]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.Germ.ram_scalar,
      ``GL3LLC.Fourier.Geometry.Piece.ram_scalar]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.Germ.symbol_scalar,
      ``GL3LLC.Fourier.Geometry.Piece.zeroDet_scalar]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.Germ.det_character]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.specialize_deformation,
      ``GL3LLC.Fourier.unified_large_conductor_comparison]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.comparison_of_small_restriction])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.Fourier.TamePower.Q_inclusion
assert_no_sorry GL3LLC.Fourier.TamePower.Q_inclusion
#print axioms GL3LLC.Fourier.TamePower.normalize_iso
assert_no_sorry GL3LLC.Fourier.TamePower.normalize_iso
#print axioms GL3LLC.Fourier.TamePower.source_generator
assert_no_sorry GL3LLC.Fourier.TamePower.source_generator
#print axioms GL3LLC.Fourier.TamePower.source_minpoly
assert_no_sorry GL3LLC.Fourier.TamePower.source_minpoly
#print axioms GL3LLC.Fourier.Component.splitting
assert_no_sorry GL3LLC.Fourier.Component.splitting
#print axioms GL3LLC.Fourier.Component.bijective
assert_no_sorry GL3LLC.Fourier.Component.bijective
#print axioms GL3LLC.Fourier.Component.split_sum
assert_no_sorry GL3LLC.Fourier.Component.split_sum
#print axioms GL3LLC.Fourier.Component.disjoint_bound
assert_no_sorry GL3LLC.Fourier.Component.disjoint_bound
#print axioms GL3LLC.Fourier.Component.split_family
assert_no_sorry GL3LLC.Fourier.Component.split_family
#print axioms GL3LLC.Fourier.Component.stable
assert_no_sorry GL3LLC.Fourier.Component.stable
#print axioms GL3LLC.Fourier.Component.equivariant
assert_no_sorry GL3LLC.Fourier.Component.equivariant
#print axioms GL3LLC.Fourier.Component.disk_conjugate
assert_no_sorry GL3LLC.Fourier.Component.disk_conjugate
#print axioms GL3LLC.Fourier.Component.integral_conjugate_div
assert_no_sorry GL3LLC.Fourier.Component.integral_conjugate_div
#print axioms GL3LLC.Fourier.Component.disk_dichotomy
assert_no_sorry GL3LLC.Fourier.Component.disk_dichotomy
#print axioms GL3LLC.Fourier.Component.positive_iff
assert_no_sorry GL3LLC.Fourier.Component.positive_iff
#print axioms GL3LLC.Fourier.Component.positive_conj_iff
assert_no_sorry GL3LLC.Fourier.Component.positive_conj_iff
#print axioms GL3LLC.Fourier.Component.positive_conj
assert_no_sorry GL3LLC.Fourier.Component.positive_conj
#print axioms GL3LLC.Fourier.Component.positive_sub
assert_no_sorry GL3LLC.Fourier.Component.positive_sub
#print axioms GL3LLC.Fourier.Component.rho_injective
assert_no_sorry GL3LLC.Fourier.Component.rho_injective
#print axioms GL3LLC.Fourier.Component.as_injective
assert_no_sorry GL3LLC.Fourier.Component.as_injective
#print axioms GL3LLC.Fourier.Component.rho_unique
assert_no_sorry GL3LLC.Fourier.Component.rho_unique
#print axioms GL3LLC.Fourier.Component.as_unique
assert_no_sorry GL3LLC.Fourier.Component.as_unique
#print axioms GL3LLC.Fourier.Component.chart_evaluation
assert_no_sorry GL3LLC.Fourier.Component.chart_evaluation
#print axioms GL3LLC.Fourier.Quartic.SourceBranch.generic_eval
assert_no_sorry GL3LLC.Fourier.Quartic.SourceBranch.generic_eval
#print axioms GL3LLC.Fourier.Quartic.IsRemainder.generic_eval
assert_no_sorry GL3LLC.Fourier.Quartic.IsRemainder.generic_eval
#print axioms GL3LLC.Fourier.Quartic.Reduction.generic_phase
assert_no_sorry GL3LLC.Fourier.Quartic.Reduction.generic_phase
#print axioms GL3LLC.Fourier.Quartic.Reduction.generic_one
assert_no_sorry GL3LLC.Fourier.Quartic.Reduction.generic_one
#print axioms GL3LLC.Fourier.Quartic.Reduction.generic_two
assert_no_sorry GL3LLC.Fourier.Quartic.Reduction.generic_two
#print axioms GL3LLC.Fourier.Quartic.make_one
assert_no_sorry GL3LLC.Fourier.Quartic.make_one
#print axioms GL3LLC.Fourier.Quartic.make_two
assert_no_sorry GL3LLC.Fourier.Quartic.make_two
#print axioms GL3LLC.Fourier.Quartic.reduce_both
assert_no_sorry GL3LLC.Fourier.Quartic.reduce_both
#print axioms GL3LLC.Fourier.Quartic.Reduced.small_roots
assert_no_sorry GL3LLC.Fourier.Quartic.Reduced.small_roots
#print axioms GL3LLC.Fourier.Quartic.Reduced.common
assert_no_sorry GL3LLC.Fourier.Quartic.Reduced.common
#print axioms GL3LLC.Fourier.Quartic.blowupZ_mem
assert_no_sorry GL3LLC.Fourier.Quartic.blowupZ_mem
#print axioms GL3LLC.Fourier.Quartic.blowup_relation
assert_no_sorry GL3LLC.Fourier.Quartic.blowup_relation
#print axioms GL3LLC.Fourier.Quartic.blowupChart_eq
assert_no_sorry GL3LLC.Fourier.Quartic.blowupChart_eq
#print axioms GL3LLC.Fourier.Quartic.source_in_blowup
assert_no_sorry GL3LLC.Fourier.Quartic.source_in_blowup
#print axioms GL3LLC.Fourier.Quartic.blowupEquiv_apply
assert_no_sorry GL3LLC.Fourier.Quartic.blowupEquiv_apply
#print axioms GL3LLC.Fourier.Quartic.blowupEquiv_X
assert_no_sorry GL3LLC.Fourier.Quartic.blowupEquiv_X
#print axioms GL3LLC.Fourier.Quartic.blowupEquiv_source
assert_no_sorry GL3LLC.Fourier.Quartic.blowupEquiv_source
#print axioms GL3LLC.Fourier.Quartic.blowup_smooth
assert_no_sorry GL3LLC.Fourier.Quartic.blowup_smooth
#print axioms GL3LLC.Fourier.Quartic.specialFiber_poly
assert_no_sorry GL3LLC.Fourier.Quartic.specialFiber_poly
#print axioms GL3LLC.Fourier.Quartic.specialFiber_X
assert_no_sorry GL3LLC.Fourier.Quartic.specialFiber_X
#print axioms GL3LLC.Fourier.Quartic.specialFiber_C
assert_no_sorry GL3LLC.Fourier.Quartic.specialFiber_C
#print axioms GL3LLC.Fourier.Quartic.specialFiber_quartic
assert_no_sorry GL3LLC.Fourier.Quartic.specialFiber_quartic
#print axioms GL3LLC.Fourier.Quartic.blowupToChart_poly
assert_no_sorry GL3LLC.Fourier.Quartic.blowupToChart_poly
#print axioms GL3LLC.Fourier.Quartic.blowupToChart_Z
assert_no_sorry GL3LLC.Fourier.Quartic.blowupToChart_Z
#print axioms GL3LLC.Fourier.Quartic.blowupToChart_source
assert_no_sorry GL3LLC.Fourier.Quartic.blowupToChart_source
#print axioms GL3LLC.Fourier.Quartic.Profile.positive
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.positive
#print axioms GL3LLC.Fourier.Quartic.Profile.small
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.small
#print axioms GL3LLC.Fourier.Quartic.Profile.leading_ord
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.leading_ord
#print axioms GL3LLC.Fourier.Quartic.Profile.lower_ord
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.lower_ord
#print axioms GL3LLC.Fourier.Quartic.Profile.beta_ord
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.beta_ord
#print axioms GL3LLC.Fourier.Quartic.Profile.beta_ne
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.beta_ne
#print axioms GL3LLC.Fourier.Quartic.Profile.time_ord
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.time_ord
#print axioms GL3LLC.Fourier.Quartic.Profile.leading_subst
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.leading_subst
#print axioms GL3LLC.Fourier.Quartic.Profile.lower_subst
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.lower_subst
#print axioms GL3LLC.Fourier.Quartic.Profile.beta_subst
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.beta_subst
#print axioms GL3LLC.Fourier.Quartic.Profile.time_subst
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.time_subst
#print axioms GL3LLC.Fourier.Quartic.Profile.subst_bounds
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.subst_bounds
#print axioms GL3LLC.Fourier.Quartic.Profile.chart
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.chart
#print axioms GL3LLC.Fourier.Quartic.Profile.finite_chart
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.finite_chart
#print axioms GL3LLC.Fourier.Quartic.Curve.polar_change
assert_no_sorry GL3LLC.Fourier.Quartic.Curve.polar_change
#print axioms GL3LLC.Fourier.Quartic.Curve.critical_change
assert_no_sorry GL3LLC.Fourier.Quartic.Curve.critical_change
#print axioms GL3LLC.Fourier.Quartic.Curve.monomial_change
assert_no_sorry GL3LLC.Fourier.Quartic.Curve.monomial_change
#print axioms GL3LLC.Fourier.Quartic.Curve.branch_eq
assert_no_sorry GL3LLC.Fourier.Quartic.Curve.branch_eq
#print axioms GL3LLC.Fourier.Quartic.Curve.kernels
assert_no_sorry GL3LLC.Fourier.Quartic.Curve.kernels
#print axioms GL3LLC.Fourier.Quartic.Profile.of_parameter
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.of_parameter

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations ++ [
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.TamePower.Q_inclusion,
      ``GL3LLC.Fourier.TamePower.normalize_iso]),
    (foundations, [
      ``GL3LLC.Fourier.TamePower.source_generator,
      ``GL3LLC.Fourier.TamePower.source_minpoly,
      ``GL3LLC.Fourier.Component.splitting,
      ``GL3LLC.Fourier.Component.bijective,
      ``GL3LLC.Fourier.Component.split_sum,
      ``GL3LLC.Fourier.Component.disjoint_bound,
      ``GL3LLC.Fourier.Component.split_family,
      ``GL3LLC.Fourier.Component.stable,
      ``GL3LLC.Fourier.Component.equivariant,
      ``GL3LLC.Fourier.Component.disk_conjugate,
      ``GL3LLC.Fourier.Component.integral_conjugate_div,
      ``GL3LLC.Fourier.Component.disk_dichotomy,
      ``GL3LLC.Fourier.Component.positive_iff,
      ``GL3LLC.Fourier.Component.positive_conj_iff,
      ``GL3LLC.Fourier.Component.positive_conj,
      ``GL3LLC.Fourier.Component.positive_sub,
      ``GL3LLC.Fourier.Component.rho_injective,
      ``GL3LLC.Fourier.Component.as_injective,
      ``GL3LLC.Fourier.Component.rho_unique,
      ``GL3LLC.Fourier.Component.as_unique,
      ``GL3LLC.Fourier.Component.chart_evaluation,
      ``GL3LLC.Fourier.Quartic.SourceBranch.generic_eval,
      ``GL3LLC.Fourier.Quartic.IsRemainder.generic_eval,
      ``GL3LLC.Fourier.Quartic.Reduction.generic_phase,
      ``GL3LLC.Fourier.Quartic.Reduction.generic_one,
      ``GL3LLC.Fourier.Quartic.Reduction.generic_two,
      ``GL3LLC.Fourier.Quartic.make_one,
      ``GL3LLC.Fourier.Quartic.make_two,
      ``GL3LLC.Fourier.Quartic.reduce_both,
      ``GL3LLC.Fourier.Quartic.Reduced.small_roots,
      ``GL3LLC.Fourier.Quartic.Reduced.common,
      ``GL3LLC.Fourier.Quartic.blowupZ_mem,
      ``GL3LLC.Fourier.Quartic.blowup_relation,
      ``GL3LLC.Fourier.Quartic.blowupChart_eq,
      ``GL3LLC.Fourier.Quartic.source_in_blowup,
      ``GL3LLC.Fourier.Quartic.blowupEquiv_apply,
      ``GL3LLC.Fourier.Quartic.blowupEquiv_X,
      ``GL3LLC.Fourier.Quartic.blowupEquiv_source,
      ``GL3LLC.Fourier.Quartic.blowup_smooth,
      ``GL3LLC.Fourier.Quartic.specialFiber_poly,
      ``GL3LLC.Fourier.Quartic.specialFiber_X,
      ``GL3LLC.Fourier.Quartic.specialFiber_C,
      ``GL3LLC.Fourier.Quartic.specialFiber_quartic,
      ``GL3LLC.Fourier.Quartic.blowupToChart_poly,
      ``GL3LLC.Fourier.Quartic.blowupToChart_Z,
      ``GL3LLC.Fourier.Quartic.blowupToChart_source,
      ``GL3LLC.Fourier.Quartic.Profile.positive,
      ``GL3LLC.Fourier.Quartic.Profile.small,
      ``GL3LLC.Fourier.Quartic.Profile.leading_ord,
      ``GL3LLC.Fourier.Quartic.Profile.lower_ord,
      ``GL3LLC.Fourier.Quartic.Profile.beta_ord,
      ``GL3LLC.Fourier.Quartic.Profile.beta_ne,
      ``GL3LLC.Fourier.Quartic.Profile.time_ord,
      ``GL3LLC.Fourier.Quartic.Profile.leading_subst,
      ``GL3LLC.Fourier.Quartic.Profile.lower_subst,
      ``GL3LLC.Fourier.Quartic.Profile.beta_subst,
      ``GL3LLC.Fourier.Quartic.Profile.time_subst,
      ``GL3LLC.Fourier.Quartic.Profile.subst_bounds,
      ``GL3LLC.Fourier.Quartic.Profile.chart,
      ``GL3LLC.Fourier.Quartic.Profile.finite_chart,
      ``GL3LLC.Fourier.Quartic.Curve.polar_change,
      ``GL3LLC.Fourier.Quartic.Curve.critical_change,
      ``GL3LLC.Fourier.Quartic.Curve.monomial_change,
      ``GL3LLC.Fourier.Quartic.Curve.branch_eq,
      ``GL3LLC.Fourier.Quartic.Curve.kernels]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Quartic.Profile.of_parameter])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.Fourier.Quartic.Profile.Graph.unique
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.Graph.unique
#print axioms GL3LLC.Fourier.Quartic.Profile.Graph.conjugate
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.Graph.conjugate
#print axioms GL3LLC.Fourier.Quartic.Profile.Graph.pair
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.Graph.pair
#print axioms GL3LLC.Fourier.Quartic.Profile.down_phase
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.down_phase
#print axioms GL3LLC.Fourier.Quartic.Profile.up_phase
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.up_phase
#print axioms GL3LLC.Fourier.Quartic.Profile.polar_origin
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.polar_origin
#print axioms GL3LLC.Fourier.Quartic.Profile.critical_origin
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.critical_origin
#print axioms GL3LLC.Fourier.Quartic.Profile.down_B_origin
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.down_B_origin
#print axioms GL3LLC.Fourier.Quartic.Profile.time_origin
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.time_origin
#print axioms GL3LLC.Fourier.Quartic.Profile.down_defined
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.down_defined
#print axioms GL3LLC.Fourier.Quartic.Profile.up_defined
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.up_defined
#print axioms GL3LLC.Fourier.Quartic.OnSource.radius
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.radius
#print axioms GL3LLC.Fourier.Quartic.OnSource.on_chart
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.on_chart
#print axioms GL3LLC.Fourier.Quartic.OnSource.graph
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.graph
#print axioms GL3LLC.Fourier.Quartic.OnSource.section_equivariant
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.section_equivariant
#print axioms GL3LLC.Fourier.Quartic.OnSource.blowup_data
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.blowup_data
#print axioms GL3LLC.Fourier.Quartic.OnSource.smooth_chart
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.smooth_chart
#print axioms GL3LLC.Fourier.Quartic.OnSource.coordinate_eq
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.coordinate_eq
#print axioms GL3LLC.Fourier.Quartic.OnSource.blowup_source
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.blowup_source
#print axioms GL3LLC.Fourier.Quartic.OnSource.source_reduces_to_zero
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.source_reduces_to_zero
#print axioms GL3LLC.Fourier.Quartic.OnSource.coordinate_small
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.coordinate_small
#print axioms GL3LLC.Fourier.Quartic.OnSource.tame_root
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.tame_root
#print axioms GL3LLC.Fourier.Quartic.OnSource.frame_good
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.frame_good
#print axioms GL3LLC.Fourier.Quartic.OnSource.frame_residual
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.frame_residual
#print axioms GL3LLC.Fourier.Quartic.OnSource.down_fits
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.down_fits
#print axioms GL3LLC.Fourier.Quartic.OnSource.up_fits
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.up_fits
#print axioms GL3LLC.Fourier.Quartic.OnSource.frame_pair
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.frame_pair
#print axioms GL3LLC.Fourier.Quartic.OnSource.frame_equivariant
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.frame_equivariant
#print axioms GL3LLC.Fourier.Quartic.OnSource.down_preserves
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.down_preserves
#print axioms GL3LLC.Fourier.Quartic.OnSource.up_preserves
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.up_preserves
#print axioms GL3LLC.Fourier.Quartic.OnSource.shift_eq
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.shift_eq
#print axioms GL3LLC.Fourier.Quartic.principal_root
assert_no_sorry GL3LLC.Fourier.Quartic.principal_root
#print axioms GL3LLC.Fourier.Quartic.blowupIdeal_eq
assert_no_sorry GL3LLC.Fourier.Quartic.blowupIdeal_eq
#print axioms GL3LLC.Fourier.Quartic.blowupIdeal_eq_iff
assert_no_sorry GL3LLC.Fourier.Quartic.blowupIdeal_eq_iff
#print axioms GL3LLC.Fourier.Quartic.coordinate_sub_factor
assert_no_sorry GL3LLC.Fourier.Quartic.coordinate_sub_factor
#print axioms GL3LLC.Fourier.Quartic.disjoint_chart_ideal
assert_no_sorry GL3LLC.Fourier.Quartic.disjoint_chart_ideal
#print axioms GL3LLC.Fourier.Quartic.disjoint_chart_map
assert_no_sorry GL3LLC.Fourier.Quartic.disjoint_chart_map
#print axioms GL3LLC.Fourier.Quartic.no_common_chart
assert_no_sorry GL3LLC.Fourier.Quartic.no_common_chart
#print axioms GL3LLC.Fourier.Quartic.disjoint_integral
assert_no_sorry GL3LLC.Fourier.Quartic.disjoint_integral
#print axioms GL3LLC.Fourier.Quartic.disjoint_coordinate
assert_no_sorry GL3LLC.Fourier.Quartic.disjoint_coordinate
#print axioms GL3LLC.Fourier.Component.infinityPhase_coeff
assert_no_sorry GL3LLC.Fourier.Component.infinityPhase_coeff
#print axioms GL3LLC.Fourier.Component.infinityPhase_ne_zero
assert_no_sorry GL3LLC.Fourier.Component.infinityPhase_ne_zero
#print axioms GL3LLC.Fourier.Component.infinityPhase_order
assert_no_sorry GL3LLC.Fourier.Component.infinityPhase_order
#print axioms GL3LLC.Fourier.Component.infinityPhase_ord
assert_no_sorry GL3LLC.Fourier.Component.infinityPhase_ord
#print axioms GL3LLC.Fourier.Component.infinityPhase_conductor
assert_no_sorry GL3LLC.Fourier.Component.infinityPhase_conductor
#print axioms GL3LLC.Fourier.Component.infinityPhase_conductor_eq
assert_no_sorry GL3LLC.Fourier.Component.infinityPhase_conductor_eq
#print axioms GL3LLC.Fourier.Component.natDegree_quartic
assert_no_sorry GL3LLC.Fourier.Component.natDegree_quartic
#print axioms GL3LLC.Fourier.Component.natDegree_quadratic
assert_no_sorry GL3LLC.Fourier.Component.natDegree_quadratic
#print axioms GL3LLC.Fourier.Component.quartic_conductor
assert_no_sorry GL3LLC.Fourier.Component.quartic_conductor
#print axioms GL3LLC.Fourier.Component.quadratic_conductor
assert_no_sorry GL3LLC.Fourier.Component.quadratic_conductor
#print axioms GL3LLC.Fourier.Component.no_fixed
assert_no_sorry GL3LLC.Fourier.Component.no_fixed
#print axioms GL3LLC.Fourier.Component.projector_self
assert_no_sorry GL3LLC.Fourier.Component.projector_self
#print axioms GL3LLC.Fourier.Component.projector_other
assert_no_sorry GL3LLC.Fourier.Component.projector_other
#print axioms GL3LLC.Fourier.Component.as_translation
assert_no_sorry GL3LLC.Fourier.Component.as_translation
#print axioms GL3LLC.Fourier.Component.Positive.integral
assert_no_sorry GL3LLC.Fourier.Component.Positive.integral
#print axioms GL3LLC.Fourier.Component.chart_integral
assert_no_sorry GL3LLC.Fourier.Component.chart_integral
#print axioms GL3LLC.Fourier.Component.Frame.ev_spec
assert_no_sorry GL3LLC.Fourier.Component.Frame.ev_spec
#print axioms GL3LLC.Fourier.Component.Frame.ev_coordinate
assert_no_sorry GL3LLC.Fourier.Component.Frame.ev_coordinate
#print axioms GL3LLC.Fourier.Component.Frame.evaluation
assert_no_sorry GL3LLC.Fourier.Component.Frame.evaluation
#print axioms GL3LLC.Fourier.Component.Frame.conjugate
assert_no_sorry GL3LLC.Fourier.Component.Frame.conjugate
#print axioms GL3LLC.Fourier.Component.Frame.shift_equation
assert_no_sorry GL3LLC.Fourier.Component.Frame.shift_equation
#print axioms GL3LLC.Fourier.Component.Frame.action_on_cover
assert_no_sorry GL3LLC.Fourier.Component.Frame.action_on_cover
#print axioms GL3LLC.Fourier.Component.Frame.summand
assert_no_sorry GL3LLC.Fourier.Component.Frame.summand
#print axioms GL3LLC.Fourier.Component.Frame.common_field
assert_no_sorry GL3LLC.Fourier.Component.Frame.common_field
#print axioms GL3LLC.Fourier.Component.Frame.same_chart
assert_no_sorry GL3LLC.Fourier.Component.Frame.same_chart
#print axioms GL3LLC.Fourier.Component.Frame.separate
assert_no_sorry GL3LLC.Fourier.Component.Frame.separate
#print axioms GL3LLC.Fourier.Component.Frame.ev_integral
assert_no_sorry GL3LLC.Fourier.Component.Frame.ev_integral
#print axioms GL3LLC.Fourier.Component.Frame.constant_root
assert_no_sorry GL3LLC.Fourier.Component.Frame.constant_root
#print axioms GL3LLC.Fourier.Component.Frame.move_coordinate
assert_no_sorry GL3LLC.Fourier.Component.Frame.move_coordinate
#print axioms GL3LLC.Fourier.Component.Frame.point_X
assert_no_sorry GL3LLC.Fourier.Component.Frame.point_X
#print axioms GL3LLC.Fourier.Component.Frame.affine_shift
assert_no_sorry GL3LLC.Fourier.Component.Frame.affine_shift
#print axioms GL3LLC.Fourier.Component.Frame.reduced_shift
assert_no_sorry GL3LLC.Fourier.Component.Frame.reduced_shift
#print axioms GL3LLC.Fourier.Component.Frame.extends_action
assert_no_sorry GL3LLC.Fourier.Component.Frame.extends_action
#print axioms GL3LLC.Fourier.Quartic.Profile.down_presents
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.down_presents
#print axioms GL3LLC.Fourier.Quartic.Profile.up_presents
assert_no_sorry GL3LLC.Fourier.Quartic.Profile.up_presents
#print axioms GL3LLC.Fourier.Quartic.OnSource.clean
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.clean
#print axioms GL3LLC.Fourier.Component.affine_clean
assert_no_sorry GL3LLC.Fourier.Component.affine_clean
#print axioms GL3LLC.Fourier.Component.quadratic_component
assert_no_sorry GL3LLC.Fourier.Component.quadratic_component
#print axioms GL3LLC.Fourier.Component.quartic_component
assert_no_sorry GL3LLC.Fourier.Component.quartic_component
#print axioms GL3LLC.Fourier.Quartic.OnSource.component_iso
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.component_iso
#print axioms GL3LLC.Fourier.Quartic.OnSource.invariant
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.invariant
#print axioms GL3LLC.Fourier.Quartic.OnSource.compare
assert_no_sorry GL3LLC.Fourier.Quartic.OnSource.compare
#print axioms GL3LLC.Fourier.Component.affine_dimension
assert_no_sorry GL3LLC.Fourier.Component.affine_dimension
#print axioms GL3LLC.Fourier.Component.composite
assert_no_sorry GL3LLC.Fourier.Component.composite
#print axioms GL3LLC.Fourier.Component.disjoint_translate
assert_no_sorry GL3LLC.Fourier.Component.disjoint_translate
#print axioms GL3LLC.Fourier.Component.intertwining
assert_no_sorry GL3LLC.Fourier.Component.intertwining
#print axioms GL3LLC.Fourier.Component.full_component
assert_no_sorry GL3LLC.Fourier.Component.full_component
#print axioms GL3LLC.Fourier.Component.stable_component
assert_no_sorry GL3LLC.Fourier.Component.stable_component
#print axioms GL3LLC.Fourier.Component.comparison
assert_no_sorry GL3LLC.Fourier.Component.comparison
#print axioms GL3LLC.Fourier.tame_compatibility
assert_no_sorry GL3LLC.Fourier.tame_compatibility
#print axioms GL3LLC.Fourier.small_restriction
assert_no_sorry GL3LLC.Fourier.small_restriction
#print axioms GL3LLC.Fourier.laurent_comparison
assert_no_sorry GL3LLC.Fourier.laurent_comparison
#print axioms GL3LLC.Fourier.correspondence_image
assert_no_sorry GL3LLC.Fourier.correspondence_image
#print axioms GL3LLC.Fourier.equal_characteristic_comparison
assert_no_sorry GL3LLC.Fourier.equal_characteristic_comparison
#print axioms GL3LLC.Fourier.Component.as_line
assert_no_sorry GL3LLC.Fourier.Component.as_line

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations, [
      ``GL3LLC.Fourier.Quartic.Profile.Graph.unique,
      ``GL3LLC.Fourier.Quartic.Profile.Graph.conjugate,
      ``GL3LLC.Fourier.Quartic.Profile.Graph.pair,
      ``GL3LLC.Fourier.Quartic.Profile.down_phase,
      ``GL3LLC.Fourier.Quartic.Profile.up_phase,
      ``GL3LLC.Fourier.Quartic.Profile.polar_origin,
      ``GL3LLC.Fourier.Quartic.Profile.critical_origin,
      ``GL3LLC.Fourier.Quartic.Profile.down_B_origin,
      ``GL3LLC.Fourier.Quartic.Profile.time_origin,
      ``GL3LLC.Fourier.Quartic.Profile.down_defined,
      ``GL3LLC.Fourier.Quartic.Profile.up_defined,
      ``GL3LLC.Fourier.Quartic.OnSource.radius,
      ``GL3LLC.Fourier.Quartic.OnSource.on_chart,
      ``GL3LLC.Fourier.Quartic.OnSource.graph,
      ``GL3LLC.Fourier.Quartic.OnSource.section_equivariant,
      ``GL3LLC.Fourier.Quartic.OnSource.blowup_data,
      ``GL3LLC.Fourier.Quartic.OnSource.smooth_chart,
      ``GL3LLC.Fourier.Quartic.OnSource.coordinate_eq,
      ``GL3LLC.Fourier.Quartic.OnSource.blowup_source,
      ``GL3LLC.Fourier.Quartic.OnSource.source_reduces_to_zero,
      ``GL3LLC.Fourier.Quartic.OnSource.coordinate_small,
      ``GL3LLC.Fourier.Quartic.OnSource.tame_root,
      ``GL3LLC.Fourier.Quartic.OnSource.frame_good,
      ``GL3LLC.Fourier.Quartic.OnSource.frame_residual,
      ``GL3LLC.Fourier.Quartic.OnSource.down_fits,
      ``GL3LLC.Fourier.Quartic.OnSource.up_fits,
      ``GL3LLC.Fourier.Quartic.OnSource.frame_pair,
      ``GL3LLC.Fourier.Quartic.OnSource.frame_equivariant,
      ``GL3LLC.Fourier.Quartic.OnSource.down_preserves,
      ``GL3LLC.Fourier.Quartic.OnSource.up_preserves,
      ``GL3LLC.Fourier.Quartic.OnSource.shift_eq,
      ``GL3LLC.Fourier.Quartic.principal_root,
      ``GL3LLC.Fourier.Quartic.blowupIdeal_eq,
      ``GL3LLC.Fourier.Quartic.blowupIdeal_eq_iff,
      ``GL3LLC.Fourier.Quartic.coordinate_sub_factor,
      ``GL3LLC.Fourier.Quartic.disjoint_chart_ideal,
      ``GL3LLC.Fourier.Quartic.disjoint_chart_map,
      ``GL3LLC.Fourier.Quartic.no_common_chart,
      ``GL3LLC.Fourier.Quartic.disjoint_integral,
      ``GL3LLC.Fourier.Quartic.disjoint_coordinate,
      ``GL3LLC.Fourier.Component.infinityPhase_coeff,
      ``GL3LLC.Fourier.Component.infinityPhase_ne_zero,
      ``GL3LLC.Fourier.Component.infinityPhase_order,
      ``GL3LLC.Fourier.Component.infinityPhase_ord,
      ``GL3LLC.Fourier.Component.infinityPhase_conductor,
      ``GL3LLC.Fourier.Component.infinityPhase_conductor_eq,
      ``GL3LLC.Fourier.Component.natDegree_quartic,
      ``GL3LLC.Fourier.Component.natDegree_quadratic,
      ``GL3LLC.Fourier.Component.quartic_conductor,
      ``GL3LLC.Fourier.Component.quadratic_conductor,
      ``GL3LLC.Fourier.Component.no_fixed,
      ``GL3LLC.Fourier.Component.projector_self,
      ``GL3LLC.Fourier.Component.projector_other,
      ``GL3LLC.Fourier.Component.as_translation,
      ``GL3LLC.Fourier.Component.Positive.integral,
      ``GL3LLC.Fourier.Component.chart_integral,
      ``GL3LLC.Fourier.Component.Frame.ev_spec,
      ``GL3LLC.Fourier.Component.Frame.ev_coordinate,
      ``GL3LLC.Fourier.Component.Frame.evaluation,
      ``GL3LLC.Fourier.Component.Frame.conjugate,
      ``GL3LLC.Fourier.Component.Frame.shift_equation,
      ``GL3LLC.Fourier.Component.Frame.action_on_cover,
      ``GL3LLC.Fourier.Component.Frame.summand,
      ``GL3LLC.Fourier.Component.Frame.common_field,
      ``GL3LLC.Fourier.Component.Frame.same_chart,
      ``GL3LLC.Fourier.Component.Frame.separate,
      ``GL3LLC.Fourier.Component.Frame.ev_integral,
      ``GL3LLC.Fourier.Component.Frame.constant_root,
      ``GL3LLC.Fourier.Component.Frame.move_coordinate,
      ``GL3LLC.Fourier.Component.Frame.point_X,
      ``GL3LLC.Fourier.Component.Frame.affine_shift,
      ``GL3LLC.Fourier.Component.Frame.reduced_shift,
      ``GL3LLC.Fourier.Component.Frame.extends_action]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Quartic.Profile.down_presents,
      ``GL3LLC.Fourier.Quartic.Profile.up_presents]),
    (foundations ++ [
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.boundary,
      ``GL3LLC.Fourier.Component.Classical.duality,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Quartic.OnSource.clean,
      ``GL3LLC.Fourier.Component.affine_clean,
      ``GL3LLC.Fourier.Component.quadratic_component,
      ``GL3LLC.Fourier.Component.quartic_component]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.boundary,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.duality,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Quartic.OnSource.component_iso]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.boundary,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.duality,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Quartic.OnSource.invariant]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.boundary,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.duality,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.extend_natural,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.summand_natural,
      ``GL3LLC.Fourier.Component.Classical.transport,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Quartic.OnSource.compare]),
    (foundations ++ [
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Component.affine_dimension]),
    (foundations ++ [
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.window], [
      ``GL3LLC.Fourier.Component.composite]),
    (foundations ++ [
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.window], [
      ``GL3LLC.Fourier.Component.disjoint_translate]),
    (foundations ++ [
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.extend_natural,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.summand_natural,
      ``GL3LLC.Fourier.Component.Classical.transport,
      ``GL3LLC.Fourier.Component.Classical.window], [
      ``GL3LLC.Fourier.Component.intertwining]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Component.full_component]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Component.stable_component]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.extend_natural,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.summand_natural,
      ``GL3LLC.Fourier.Component.Classical.transport,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Component.comparison]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.boundary,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.duality,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.extend_natural,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.summand_natural,
      ``GL3LLC.Fourier.Component.Classical.transport,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.tame_compatibility,
      ``GL3LLC.Fourier.small_restriction]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.boundary,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.duality,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.extend_natural,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.summand_natural,
      ``GL3LLC.Fourier.Component.Classical.transport,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.laurent_comparison,
      ``GL3LLC.Fourier.correspondence_image]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.boundary,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.duality,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.extend_natural,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.summand_natural,
      ``GL3LLC.Fourier.Component.Classical.transport,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.equal_characteristic_comparison]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Component.as_line])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.LaurentEmbedding.eq_embed
assert_no_sorry GL3LLC.LaurentEmbedding.eq_embed
#print axioms GL3LLC.LocalWeil.permutationTensor_one
assert_no_sorry GL3LLC.LocalWeil.permutationTensor_one
#print axioms GL3LLC.LocalIdentification.continuous
assert_no_sorry GL3LLC.LocalIdentification.continuous
#print axioms GL3LLC.LocalIdentification.finite
assert_no_sorry GL3LLC.LocalIdentification.finite
#print axioms GL3LLC.LocalIdentification.degree
assert_no_sorry GL3LLC.LocalIdentification.degree
#print axioms GL3LLC.LocalIdentification.separable
assert_no_sorry GL3LLC.LocalIdentification.separable
#print axioms GL3LLC.LocalIdentification.residue
assert_no_sorry GL3LLC.LocalIdentification.residue
#print axioms GL3LLC.LocalIdentification.filtration
assert_no_sorry GL3LLC.LocalIdentification.filtration
#print axioms GL3LLC.LocalIdentification.psi_map
assert_no_sorry GL3LLC.LocalIdentification.psi_map
#print axioms GL3LLC.LocalIdentification.conductor
assert_no_sorry GL3LLC.LocalIdentification.conductor
#print axioms GL3LLC.LocalIdentification.norm
assert_no_sorry GL3LLC.LocalIdentification.norm
#print axioms GL3LLC.LocalIdentification.coefficient
assert_no_sorry GL3LLC.LocalIdentification.coefficient
#print axioms GL3LLC.LocalIdentification.pull_norm
assert_no_sorry GL3LLC.LocalIdentification.pull_norm
#print axioms GL3LLC.LocalIdentification.power
assert_no_sorry GL3LLC.LocalIdentification.power
#print axioms GL3LLC.LocalIdentification.residueEquiv_apply
assert_no_sorry GL3LLC.LocalIdentification.residueEquiv_apply
#print axioms GL3LLC.LocalIdentification.basePsi_equiv
assert_no_sorry GL3LLC.LocalIdentification.basePsi_equiv
#print axioms GL3LLC.LocalIdentification.leading_square
assert_no_sorry GL3LLC.LocalIdentification.leading_square
#print axioms GL3LLC.LocalIdentification.integers_surjective
assert_no_sorry GL3LLC.LocalIdentification.integers_surjective
#print axioms GL3LLC.LocalIdentification.normalized
assert_no_sorry GL3LLC.LocalIdentification.normalized
#print axioms GL3LLC.LocalIdentification.normalized_of_residueCharacteristic
assert_no_sorry GL3LLC.LocalIdentification.normalized_of_residueCharacteristic
#print axioms GL3LLC.FieldSquare.basis_repr
assert_no_sorry GL3LLC.FieldSquare.basis_repr
#print axioms GL3LLC.FieldSquare.basis_apply
assert_no_sorry GL3LLC.FieldSquare.basis_apply
#print axioms GL3LLC.FieldSquare.leftMulMatrix_map
assert_no_sorry GL3LLC.FieldSquare.leftMulMatrix_map
#print axioms GL3LLC.FieldSquare.finrank_map
assert_no_sorry GL3LLC.FieldSquare.finrank_map
#print axioms GL3LLC.FieldSquare.trace_map
assert_no_sorry GL3LLC.FieldSquare.trace_map
#print axioms GL3LLC.FieldSquare.norm_map
assert_no_sorry GL3LLC.FieldSquare.norm_map
#print axioms GL3LLC.FieldSquare.norm_units
assert_no_sorry GL3LLC.FieldSquare.norm_units
#print axioms GL3LLC.FieldSquare.scalar
assert_no_sorry GL3LLC.FieldSquare.scalar
#print axioms GL3LLC.FieldSquare.twist_point
assert_no_sorry GL3LLC.FieldSquare.twist_point
#print axioms GL3LLC.FieldSquare.adapted
assert_no_sorry GL3LLC.FieldSquare.adapted
#print axioms GL3LLC.FieldSquare.scalar_action
assert_no_sorry GL3LLC.FieldSquare.scalar_action
#print axioms GL3LLC.FieldSquare.commonResidue_map
assert_no_sorry GL3LLC.FieldSquare.commonResidue_map
#print axioms GL3LLC.FieldSquare.gaussian
assert_no_sorry GL3LLC.FieldSquare.gaussian
#print axioms GL3LLC.Fourier.teichmuller_extension
assert_no_sorry GL3LLC.Fourier.teichmuller_extension
#print axioms GL3LLC.Fourier.laurent_field_coordinates
assert_no_sorry GL3LLC.Fourier.laurent_field_coordinates
#print axioms GL3LLC.Fourier.coordinatePsi_exp
assert_no_sorry GL3LLC.Fourier.coordinatePsi_exp
#print axioms GL3LLC.Fourier.coordinatePsi_conductor
assert_no_sorry GL3LLC.Fourier.coordinatePsi_conductor
#print axioms GL3LLC.Fourier.coordinatePsi_normalized
assert_no_sorry GL3LLC.Fourier.coordinatePsi_normalized
#print axioms GL3LLC.Fourier.powerParam_order
assert_no_sorry GL3LLC.Fourier.powerParam_order
#print axioms GL3LLC.Fourier.powerCoefficient_teichmuller
assert_no_sorry GL3LLC.Fourier.powerCoefficient_teichmuller
#print axioms GL3LLC.ExactUnitCharacters.normalizedOneEquiv
assert_no_sorry GL3LLC.ExactUnitCharacters.normalizedOneEquiv
#print axioms GL3LLC.ExactUnitCharacters.finite_normalized_one
assert_no_sorry GL3LLC.ExactUnitCharacters.finite_normalized_one
#print axioms GL3LLC.ExactUnitCharacters.card_normalized_one
assert_no_sorry GL3LLC.ExactUnitCharacters.card_normalized_one
#print axioms GL3LLC.Fourier.PowerField.degree
assert_no_sorry GL3LLC.Fourier.PowerField.degree
#print axioms GL3LLC.Fourier.PowerField.ramification
assert_no_sorry GL3LLC.Fourier.PowerField.ramification
#print axioms GL3LLC.Fourier.PowerField.residue
assert_no_sorry GL3LLC.Fourier.PowerField.residue
#print axioms GL3LLC.Fourier.PowerField.separable
assert_no_sorry GL3LLC.Fourier.PowerField.separable
#print axioms GL3LLC.Fourier.PowerField.uniformizer_ord
assert_no_sorry GL3LLC.Fourier.PowerField.uniformizer_ord
#print axioms GL3LLC.Fourier.PowerField.uniformizer_pow
assert_no_sorry GL3LLC.Fourier.PowerField.uniformizer_pow
#print axioms GL3LLC.Fourier.PowerField.exists_uniformizer
assert_no_sorry GL3LLC.Fourier.PowerField.exists_uniformizer
#print axioms GL3LLC.Fourier.PowerField.residueCard_eq
assert_no_sorry GL3LLC.Fourier.PowerField.residueCard_eq
#print axioms GL3LLC.Fourier.PowerField.basis_gen
assert_no_sorry GL3LLC.Fourier.PowerField.basis_gen
#print axioms GL3LLC.Fourier.PowerField.minpoly_uniformizer
assert_no_sorry GL3LLC.Fourier.PowerField.minpoly_uniformizer
#print axioms GL3LLC.TamePowerFree.layer_quotient
assert_no_sorry GL3LLC.TamePowerFree.layer_quotient
#print axioms GL3LLC.TamePowerFree.leading_fixed
assert_no_sorry GL3LLC.TamePowerFree.leading_fixed
#print axioms GL3LLC.TamePowerFree.free
assert_no_sorry GL3LLC.TamePowerFree.free
#print axioms GL3LLC.TamePowerIsomorphisms.equiv
assert_no_sorry GL3LLC.TamePowerIsomorphisms.equiv
#print axioms GL3LLC.TamePowerIsomorphisms.equiv_apply
assert_no_sorry GL3LLC.TamePowerIsomorphisms.equiv_apply
#print axioms GL3LLC.TamePowerIsomorphisms.equiv_symm_apply
assert_no_sorry GL3LLC.TamePowerIsomorphisms.equiv_symm_apply
#print axioms GL3LLC.TamePowerIsomorphisms.exists_equiv
assert_no_sorry GL3LLC.TamePowerIsomorphisms.exists_equiv
#print axioms GL3LLC.LocalWeil.inclusion_surjective_one
assert_no_sorry GL3LLC.LocalWeil.inclusion_surjective_one
#print axioms GL3LLC.LocalWeil.irreducible_restrict_one
assert_no_sorry GL3LLC.LocalWeil.irreducible_restrict_one
#print axioms GL3LLC.LocalIdentification.weil
assert_no_sorry GL3LLC.LocalIdentification.weil
#print axioms GL3LLC.LocalWeil.langlandsConstant_one_extension
assert_no_sorry GL3LLC.LocalWeil.langlandsConstant_one_extension
#print axioms GL3LLC.LocalWeil.epsilon_restrict_one
assert_no_sorry GL3LLC.LocalWeil.epsilon_restrict_one
#print axioms GL3LLC.LocalWeil.lineEpsilon_one_extension
assert_no_sorry GL3LLC.LocalWeil.lineEpsilon_one_extension
#print axioms GL3LLC.LocalIdentification.line
assert_no_sorry GL3LLC.LocalIdentification.line
#print axioms GL3LLC.LocalIdentification.det
assert_no_sorry GL3LLC.LocalIdentification.det
#print axioms GL3LLC.LocalIdentification.epsilon
assert_no_sorry GL3LLC.LocalIdentification.epsilon
#print axioms GL3LLC.FieldSquare.matrix_epsilon
assert_no_sorry GL3LLC.FieldSquare.matrix_epsilon
#print axioms GL3LLC.FieldSquare.comparison
assert_no_sorry GL3LLC.FieldSquare.comparison
#print axioms GL3LLC.Fourier.comparison_in_coordinates
assert_no_sorry GL3LLC.Fourier.comparison_in_coordinates
#print axioms GL3LLC.Fourier.realizes_exists
assert_no_sorry GL3LLC.Fourier.realizes_exists
#print axioms GL3LLC.Fourier.coordinate_comparison
assert_no_sorry GL3LLC.Fourier.coordinate_comparison
#print axioms GL3LLC.Fourier.coordinate_image
assert_no_sorry GL3LLC.Fourier.coordinate_image
#print axioms GL3LLC.Fourier.prime_swan
assert_no_sorry GL3LLC.Fourier.prime_swan
#print axioms GL3LLC.RankThree.Correspondence.equal_image
assert_no_sorry GL3LLC.RankThree.Correspondence.equal_image
#print axioms GL3LLC.RankThree.Correspondence.equal_minimal
assert_no_sorry GL3LLC.RankThree.Correspondence.equal_minimal
#print axioms GL3LLC.RankThree.Correspondence.equal_untwist
assert_no_sorry GL3LLC.RankThree.Correspondence.equal_untwist

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations, [
      ``GL3LLC.LaurentEmbedding.eq_embed,
      ``GL3LLC.LocalWeil.permutationTensor_one,
      ``GL3LLC.LocalIdentification.continuous,
      ``GL3LLC.LocalIdentification.finite,
      ``GL3LLC.LocalIdentification.degree,
      ``GL3LLC.LocalIdentification.separable,
      ``GL3LLC.LocalIdentification.residue,
      ``GL3LLC.LocalIdentification.filtration,
      ``GL3LLC.LocalIdentification.psi_map,
      ``GL3LLC.LocalIdentification.conductor,
      ``GL3LLC.LocalIdentification.norm,
      ``GL3LLC.LocalIdentification.coefficient,
      ``GL3LLC.LocalIdentification.pull_norm,
      ``GL3LLC.LocalIdentification.power,
      ``GL3LLC.LocalIdentification.residueEquiv_apply,
      ``GL3LLC.LocalIdentification.basePsi_equiv,
      ``GL3LLC.LocalIdentification.leading_square,
      ``GL3LLC.LocalIdentification.integers_surjective,
      ``GL3LLC.LocalIdentification.normalized,
      ``GL3LLC.LocalIdentification.normalized_of_residueCharacteristic,
      ``GL3LLC.FieldSquare.basis_repr,
      ``GL3LLC.FieldSquare.basis_apply,
      ``GL3LLC.FieldSquare.leftMulMatrix_map,
      ``GL3LLC.FieldSquare.finrank_map,
      ``GL3LLC.FieldSquare.trace_map,
      ``GL3LLC.FieldSquare.norm_map,
      ``GL3LLC.FieldSquare.norm_units,
      ``GL3LLC.FieldSquare.scalar,
      ``GL3LLC.FieldSquare.twist_point,
      ``GL3LLC.FieldSquare.adapted,
      ``GL3LLC.FieldSquare.scalar_action,
      ``GL3LLC.FieldSquare.commonResidue_map,
      ``GL3LLC.FieldSquare.gaussian,
      ``GL3LLC.Fourier.teichmuller_extension,
      ``GL3LLC.Fourier.laurent_field_coordinates,
      ``GL3LLC.Fourier.coordinatePsi_exp,
      ``GL3LLC.Fourier.coordinatePsi_conductor,
      ``GL3LLC.Fourier.coordinatePsi_normalized,
      ``GL3LLC.Fourier.powerParam_order,
      ``GL3LLC.Fourier.powerCoefficient_teichmuller,
      ``GL3LLC.ExactUnitCharacters.normalizedOneEquiv,
      ``GL3LLC.ExactUnitCharacters.finite_normalized_one,
      ``GL3LLC.ExactUnitCharacters.card_normalized_one,
      ``GL3LLC.Fourier.PowerField.degree,
      ``GL3LLC.Fourier.PowerField.ramification,
      ``GL3LLC.Fourier.PowerField.residue,
      ``GL3LLC.Fourier.PowerField.separable,
      ``GL3LLC.Fourier.PowerField.uniformizer_ord,
      ``GL3LLC.Fourier.PowerField.uniformizer_pow,
      ``GL3LLC.Fourier.PowerField.exists_uniformizer,
      ``GL3LLC.Fourier.PowerField.residueCard_eq,
      ``GL3LLC.Fourier.PowerField.basis_gen,
      ``GL3LLC.Fourier.PowerField.minpoly_uniformizer,
      ``GL3LLC.TamePowerFree.layer_quotient,
      ``GL3LLC.TamePowerFree.leading_fixed,
      ``GL3LLC.TamePowerFree.free,
      ``GL3LLC.TamePowerIsomorphisms.equiv,
      ``GL3LLC.TamePowerIsomorphisms.equiv_apply,
      ``GL3LLC.TamePowerIsomorphisms.equiv_symm_apply,
      ``GL3LLC.TamePowerIsomorphisms.exists_equiv]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists], [
      ``GL3LLC.LocalWeil.inclusion_surjective_one,
      ``GL3LLC.LocalWeil.irreducible_restrict_one,
      ``GL3LLC.LocalIdentification.weil]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.LocalWeil.langlandsConstant_one_extension]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.vector_induction], [
      ``GL3LLC.LocalWeil.epsilon_restrict_one]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.LocalWeil.lineEpsilon_one_extension,
      ``GL3LLC.LocalIdentification.line]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.LocalIdentification.det]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.vector_induction], [
      ``GL3LLC.LocalIdentification.epsilon]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.FieldSquare.matrix_epsilon]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.Section17ClassicalDepth.swanConductor], [
      ``GL3LLC.FieldSquare.comparison]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.boundary,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.duality,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.extend_natural,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.summand_natural,
      ``GL3LLC.Fourier.Component.Classical.transport,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.comparison_in_coordinates,
      ``GL3LLC.Fourier.realizes_exists]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.boundary,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.duality,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.extend_natural,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.summand_natural,
      ``GL3LLC.Fourier.Component.Classical.transport,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.coordinate_comparison,
      ``GL3LLC.Fourier.coordinate_image,
      ``GL3LLC.Fourier.prime_swan,
      ``GL3LLC.RankThree.Correspondence.equal_image,
      ``GL3LLC.RankThree.Correspondence.equal_minimal]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.DeligneHenniart.irreducible_line,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Component.Classical.adjunction,
      ``GL3LLC.Fourier.Component.Classical.affineLine,
      ``GL3LLC.Fourier.Component.Classical.affine_top,
      ``GL3LLC.Fourier.Component.Classical.affine_zero,
      ``GL3LLC.Fourier.Component.Classical.boundary,
      ``GL3LLC.Fourier.Component.Classical.direct_sum,
      ``GL3LLC.Fourier.Component.Classical.duality,
      ``GL3LLC.Fourier.Component.Classical.empty_support,
      ``GL3LLC.Fourier.Component.Classical.extend_natural,
      ``GL3LLC.Fourier.Component.Classical.factors,
      ``GL3LLC.Fourier.Component.Classical.finite_projection,
      ``GL3LLC.Fourier.Component.Classical.gos,
      ``GL3LLC.Fourier.Component.Classical.nearby,
      ``GL3LLC.Fourier.Component.Classical.summand_natural,
      ``GL3LLC.Fourier.Component.Classical.transport,
      ``GL3LLC.Fourier.Component.Classical.window,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.RankThree.Correspondence.equal_untwist])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.Fourier.PowerField.exists_generator
assert_no_sorry GL3LLC.Fourier.PowerField.exists_generator
#print axioms GL3LLC.Fourier.PowerField.classification
assert_no_sorry GL3LLC.Fourier.PowerField.classification
#print axioms GL3LLC.Fourier.PowerField.isoEquiv
assert_no_sorry GL3LLC.Fourier.PowerField.isoEquiv
#print axioms GL3LLC.Fourier.PowerField.autEquiv
assert_no_sorry GL3LLC.Fourier.PowerField.autEquiv
#print axioms GL3LLC.Fourier.PowerField.aut_card
assert_no_sorry GL3LLC.Fourier.PowerField.aut_card
#print axioms GL3LLC.TameUnitTransport.residue_eq
assert_no_sorry GL3LLC.TameUnitTransport.residue_eq
#print axioms GL3LLC.TameUnitTransport.order
assert_no_sorry GL3LLC.TameUnitTransport.order
#print axioms GL3LLC.TameUnitTransport.units_filtration
assert_no_sorry GL3LLC.TameUnitTransport.units_filtration
#print axioms GL3LLC.TameUnitTransport.pull_conductor
assert_no_sorry GL3LLC.TameUnitTransport.pull_conductor
#print axioms GL3LLC.TameUnitTransport.pull_restrict
assert_no_sorry GL3LLC.TameUnitTransport.pull_restrict
#print axioms GL3LLC.TameUnitTransport.pull_trans
assert_no_sorry GL3LLC.TameUnitTransport.pull_trans
#print axioms GL3LLC.TameUnitTransport.pull_injective
assert_no_sorry GL3LLC.TameUnitTransport.pull_injective
#print axioms GL3LLC.TameUnitTransport.pullEquiv
assert_no_sorry GL3LLC.TameUnitTransport.pullEquiv
#print axioms GL3LLC.Fourier.TamePair.cls_eq
assert_no_sorry GL3LLC.Fourier.TamePair.cls_eq
#print axioms GL3LLC.Fourier.TamePair.extension_restrict
assert_no_sorry GL3LLC.Fourier.TamePair.extension_restrict
#print axioms GL3LLC.Fourier.TamePair.free
assert_no_sorry GL3LLC.Fourier.TamePair.free
#print axioms GL3LLC.Fourier.TamePair.unique
assert_no_sorry GL3LLC.Fourier.TamePair.unique
#print axioms GL3LLC.Fourier.TamePair.frames
assert_no_sorry GL3LLC.Fourier.TamePair.frames
#print axioms GL3LLC.Fourier.TamePair.transport_bijective
assert_no_sorry GL3LLC.Fourier.TamePair.transport_bijective
#print axioms GL3LLC.Fourier.TamePair.fiber_card
assert_no_sorry GL3LLC.Fourier.TamePair.fiber_card
#print axioms GL3LLC.Fourier.TamePair.card
assert_no_sorry GL3LLC.Fourier.TamePair.card
#print axioms GL3LLC.LocalWeil.InertiaIso.refl
assert_no_sorry GL3LLC.LocalWeil.InertiaIso.refl
#print axioms GL3LLC.LocalWeil.InertiaIso.symm
assert_no_sorry GL3LLC.LocalWeil.InertiaIso.symm
#print axioms GL3LLC.LocalWeil.InertiaIso.trans
assert_no_sorry GL3LLC.LocalWeil.InertiaIso.trans
#print axioms GL3LLC.LocalWeil.InertiaIso.of_iso
assert_no_sorry GL3LLC.LocalWeil.InertiaIso.of_iso
#print axioms GL3LLC.LocalWeil.InertiaIso.twist
assert_no_sorry GL3LLC.LocalWeil.InertiaIso.twist
#print axioms GL3LLC.LocalWeil.InertiaIso.exists_twist
assert_no_sorry GL3LLC.LocalWeil.InertiaIso.exists_twist
#print axioms GL3LLC.LocalIdentification.symm_units
assert_no_sorry GL3LLC.LocalIdentification.symm_units
#print axioms GL3LLC.Fourier.fieldClassEquiv
assert_no_sorry GL3LLC.Fourier.fieldClassEquiv
#print axioms GL3LLC.Fourier.fieldClass_card
assert_no_sorry GL3LLC.Fourier.fieldClass_card
#print axioms GL3LLC.Fourier.Source.inverseRank_pos
assert_no_sorry GL3LLC.Fourier.Source.inverseRank_pos
#print axioms GL3LLC.Fourier.target_range
assert_no_sorry GL3LLC.Fourier.target_range
#print axioms GL3LLC.Fourier.TamePair.level_eq
assert_no_sorry GL3LLC.Fourier.TamePair.level_eq
#print axioms GL3LLC.Fourier.induced_inertia_iff
assert_no_sorry GL3LLC.Fourier.induced_inertia_iff
#print axioms GL3LLC.Fourier.TamePair.level_surjective
assert_no_sorry GL3LLC.Fourier.TamePair.level_surjective
#print axioms GL3LLC.Fourier.TamePair.inductionEquiv
assert_no_sorry GL3LLC.Fourier.TamePair.inductionEquiv
#print axioms GL3LLC.Fourier.TamePair.source_count
assert_no_sorry GL3LLC.Fourier.TamePair.source_count
#print axioms GL3LLC.LocalWeil.artin_induced
assert_no_sorry GL3LLC.LocalWeil.artin_induced
#print axioms GL3LLC.LocalWeil.swan_tame_induced
assert_no_sorry GL3LLC.LocalWeil.swan_tame_induced
#print axioms GL3LLC.LocalWeil.tame_inducing_conductor
assert_no_sorry GL3LLC.LocalWeil.tame_inducing_conductor
#print axioms GL3LLC.LocalWeil.InertiaIso.iff_twist
assert_no_sorry GL3LLC.LocalWeil.InertiaIso.iff_twist
#print axioms GL3LLC.Fourier.WeilLevel.inertia
assert_no_sorry GL3LLC.Fourier.WeilLevel.inertia
#print axioms GL3LLC.Fourier.WeilLevel.cls_eq
assert_no_sorry GL3LLC.Fourier.WeilLevel.cls_eq
#print axioms GL3LLC.Fourier.WeilLevel.orbit_eq
assert_no_sorry GL3LLC.Fourier.WeilLevel.orbit_eq
#print axioms GL3LLC.Fourier.WeilLevel.orbitEquiv
assert_no_sorry GL3LLC.Fourier.WeilLevel.orbitEquiv
#print axioms GL3LLC.Fourier.WeilLevel.orbit_surjective
assert_no_sorry GL3LLC.Fourier.WeilLevel.orbit_surjective
#print axioms GL3LLC.Fourier.WeilLevel.normalized_properties
assert_no_sorry GL3LLC.Fourier.WeilLevel.normalized_properties
#print axioms GL3LLC.LocalIdentification.weil_det_units
assert_no_sorry GL3LLC.LocalIdentification.weil_det_units
#print axioms GL3LLC.LocalIdentification.weil_artin
assert_no_sorry GL3LLC.LocalIdentification.weil_artin
#print axioms GL3LLC.LocalIdentification.weil_swan
assert_no_sorry GL3LLC.LocalIdentification.weil_swan
#print axioms GL3LLC.LocalIdentification.weil_cls_inj
assert_no_sorry GL3LLC.LocalIdentification.weil_cls_inj
#print axioms GL3LLC.LocalIdentification.normalizedWeil_equiv
assert_no_sorry GL3LLC.LocalIdentification.normalizedWeil_equiv
#print axioms GL3LLC.LocalIdentification.normalizedWeil_card
assert_no_sorry GL3LLC.LocalIdentification.normalizedWeil_card
#print axioms GL3LLC.Fourier.swan_equiv
assert_no_sorry GL3LLC.Fourier.swan_equiv
#print axioms GL3LLC.Fourier.inducing_line
assert_no_sorry GL3LLC.Fourier.inducing_line
#print axioms GL3LLC.Fourier.induced_iso
assert_no_sorry GL3LLC.Fourier.induced_iso
#print axioms GL3LLC.Fourier.Laumon.inverse_simple
assert_no_sorry GL3LLC.Fourier.Laumon.inverse_simple
#print axioms GL3LLC.Fourier.forward_iff
assert_no_sorry GL3LLC.Fourier.forward_iff
#print axioms GL3LLC.Fourier.forward_eq
assert_no_sorry GL3LLC.Fourier.forward_eq
#print axioms GL3LLC.Fourier.forward_surjective
assert_no_sorry GL3LLC.Fourier.forward_surjective
#print axioms GL3LLC.Fourier.fourierOrbitEquiv
assert_no_sorry GL3LLC.Fourier.fourierOrbitEquiv
#print axioms GL3LLC.Fourier.tameOrbitEquiv
assert_no_sorry GL3LLC.Fourier.tameOrbitEquiv
#print axioms GL3LLC.Fourier.fourier_orbit_count
assert_no_sorry GL3LLC.Fourier.fourier_orbit_count
#print axioms GL3LLC.Fourier.fourier_normalized_laurent
assert_no_sorry GL3LLC.Fourier.fourier_normalized_laurent
#print axioms GL3LLC.Fourier.fourier_normalized_count
assert_no_sorry GL3LLC.Fourier.fourier_normalized_count

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations, [
      ``GL3LLC.Fourier.PowerField.exists_generator,
      ``GL3LLC.Fourier.PowerField.classification,
      ``GL3LLC.Fourier.PowerField.isoEquiv,
      ``GL3LLC.Fourier.PowerField.autEquiv,
      ``GL3LLC.Fourier.PowerField.aut_card,
      ``GL3LLC.TameUnitTransport.residue_eq,
      ``GL3LLC.TameUnitTransport.order,
      ``GL3LLC.TameUnitTransport.units_filtration,
      ``GL3LLC.TameUnitTransport.pull_conductor,
      ``GL3LLC.TameUnitTransport.pull_restrict,
      ``GL3LLC.TameUnitTransport.pull_trans,
      ``GL3LLC.TameUnitTransport.pull_injective,
      ``GL3LLC.TameUnitTransport.pullEquiv,
      ``GL3LLC.Fourier.TamePair.cls_eq,
      ``GL3LLC.Fourier.TamePair.extension_restrict,
      ``GL3LLC.Fourier.TamePair.free,
      ``GL3LLC.Fourier.TamePair.unique,
      ``GL3LLC.Fourier.TamePair.frames,
      ``GL3LLC.Fourier.TamePair.transport_bijective,
      ``GL3LLC.Fourier.TamePair.fiber_card,
      ``GL3LLC.Fourier.TamePair.card,
      ``GL3LLC.LocalWeil.InertiaIso.refl,
      ``GL3LLC.LocalWeil.InertiaIso.symm,
      ``GL3LLC.LocalWeil.InertiaIso.trans,
      ``GL3LLC.LocalWeil.InertiaIso.of_iso,
      ``GL3LLC.LocalWeil.InertiaIso.twist,
      ``GL3LLC.LocalWeil.InertiaIso.exists_twist,
      ``GL3LLC.LocalIdentification.symm_units,
      ``GL3LLC.Fourier.fieldClassEquiv,
      ``GL3LLC.Fourier.fieldClass_card,
      ``GL3LLC.Fourier.Source.inverseRank_pos,
      ``GL3LLC.Fourier.target_range]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.bh_iso,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.TamePair.level_eq,
      ``GL3LLC.Fourier.induced_inertia_iff]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.bh_iso,
      ``GL3LLC.Fourier.bh_surjective,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.TamePair.level_surjective,
      ``GL3LLC.Fourier.TamePair.inductionEquiv,
      ``GL3LLC.Fourier.TamePair.source_count]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.LocalWeil.artin_induced]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.LocalWeil.swan_tame_induced,
      ``GL3LLC.LocalWeil.tame_inducing_conductor]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.LocalWeil.InertiaIso.iff_twist]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.WeilLevel.inertia]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor], [
      ``GL3LLC.Fourier.WeilLevel.cls_eq]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.WeilLevel.orbit_eq,
      ``GL3LLC.Fourier.WeilLevel.orbitEquiv]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.WeilLevel.orbit_surjective]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.WeilLevel.normalized_properties]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.LocalIdentification.weil_det_units]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.vector_induction], [
      ``GL3LLC.LocalIdentification.weil_artin,
      ``GL3LLC.LocalIdentification.weil_swan]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists], [
      ``GL3LLC.LocalIdentification.weil_cls_inj]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.vector_induction], [
      ``GL3LLC.LocalIdentification.normalizedWeil_equiv,
      ``GL3LLC.LocalIdentification.normalizedWeil_card]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso], [
      ``GL3LLC.Fourier.swan_equiv]),
    (foundations ++ [
      ``GL3LLC.Fourier.bh_surjective,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.inducing_line]),
    (foundations ++ [
      ``GL3LLC.Fourier.bh_iso,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.induced_iso]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.inverseCycles,
      ``GL3LLC.Fourier.Laumon.inverse_equivalence,
      ``GL3LLC.Fourier.Laumon.inverse_monodromy,
      ``GL3LLC.LocalWeil.artinConductor], [
      ``GL3LLC.Fourier.Laumon.inverse_simple]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.geometric_equivalence,
      ``GL3LLC.Fourier.Laumon.inverseCycles,
      ``GL3LLC.Fourier.Laumon.inverse_equivalence,
      ``GL3LLC.Fourier.Laumon.inverse_monodromy,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree], [
      ``GL3LLC.Fourier.forward_iff,
      ``GL3LLC.Fourier.forward_eq,
      ``GL3LLC.Fourier.forward_surjective,
      ``GL3LLC.Fourier.fourierOrbitEquiv]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.geometric_equivalence,
      ``GL3LLC.Fourier.Laumon.inverseCycles,
      ``GL3LLC.Fourier.Laumon.inverse_equivalence,
      ``GL3LLC.Fourier.Laumon.inverse_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.bh_iso,
      ``GL3LLC.Fourier.bh_surjective,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.tameOrbitEquiv,
      ``GL3LLC.Fourier.fourier_orbit_count,
      ``GL3LLC.Fourier.fourier_normalized_laurent]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.geometric_equivalence,
      ``GL3LLC.Fourier.Laumon.inverseCycles,
      ``GL3LLC.Fourier.Laumon.inverse_equivalence,
      ``GL3LLC.Fourier.Laumon.inverse_monodromy,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.bh_iso,
      ``GL3LLC.Fourier.bh_surjective,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.vector_induction], [
      ``GL3LLC.Fourier.fourier_normalized_count])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.Full.Parameter.Isomorphic.N_zero_iff
assert_no_sorry GL3LLC.Full.Parameter.Isomorphic.N_zero_iff
#print axioms GL3LLC.Full.Parameter.Split.N_zero_iff
assert_no_sorry GL3LLC.Full.Parameter.Split.N_zero_iff
#print axioms GL3LLC.Full.absolute_recMap
assert_no_sorry GL3LLC.Full.absolute_recMap
#print axioms GL3LLC.Full.Decomposes.N_zero_iff
assert_no_sorry GL3LLC.Full.Decomposes.N_zero_iff
#print axioms GL3LLC.Full.Decomposes.N_zero_three_lines
assert_no_sorry GL3LLC.Full.Decomposes.N_zero_three_lines
#print axioms GL3LLC.Full.Decomposes.N_ne_zero_special
assert_no_sorry GL3LLC.Full.Decomposes.N_ne_zero_special
#print axioms GL3LLC.Full.Decomposes.N_zero_two_line
assert_no_sorry GL3LLC.Full.Decomposes.N_zero_two_line
#print axioms GL3LLC.Full.Decomposes.N_ne_zero_special_line
assert_no_sorry GL3LLC.Full.Decomposes.N_ne_zero_special_line
#print axioms GL3LLC.Full.special_N_eq_zero_iff
assert_no_sorry GL3LLC.Full.special_N_eq_zero_iff
#print axioms GL3LLC.Full.blocks_special
assert_no_sorry GL3LLC.Full.blocks_special
#print axioms GL3LLC.Full.N_zero_of_blocks_three_lines
assert_no_sorry GL3LLC.Full.N_zero_of_blocks_three_lines
#print axioms GL3LLC.Full.N_ne_zero_of_blocks_special
assert_no_sorry GL3LLC.Full.N_ne_zero_of_blocks_special
#print axioms GL3LLC.Full.N_zero_of_blocks_two_line
assert_no_sorry GL3LLC.Full.N_zero_of_blocks_two_line
#print axioms GL3LLC.Full.N_ne_zero_of_blocks_special_line
assert_no_sorry GL3LLC.Full.N_ne_zero_of_blocks_special_line
#print axioms GL3LLC.Full.blocks_determinant
assert_no_sorry GL3LLC.Full.blocks_determinant
#print axioms GL3LLC.Full.determinant_zero
assert_no_sorry GL3LLC.Full.determinant_zero
#print axioms GL3LLC.Full.detLine_apply
assert_no_sorry GL3LLC.Full.detLine_apply
#print axioms GL3LLC.Full.detLine_smooth
assert_no_sorry GL3LLC.Full.detLine_smooth
#print axioms GL3LLC.Full.detLine_irreducible
assert_no_sorry GL3LLC.Full.detLine_irreducible
#print axioms GL3LLC.Full.detLine_dim
assert_no_sorry GL3LLC.Full.detLine_dim
#print axioms GL3LLC.Full.detLine_admissible
assert_no_sorry GL3LLC.Full.detLine_admissible
#print axioms GL3LLC.Full.detLine_scalar
assert_no_sorry GL3LLC.Full.detLine_scalar
#print axioms GL3LLC.Full.detLine_twist_mul
assert_no_sorry GL3LLC.Full.detLine_twist_mul
#print axioms GL3LLC.Full.detLine_twist
assert_no_sorry GL3LLC.Full.detLine_twist
#print axioms GL3LLC.Full.absolute_apply
assert_no_sorry GL3LLC.Full.absolute_apply
#print axioms GL3LLC.Full.halfBorel_absolute
assert_no_sorry GL3LLC.Full.halfBorel_absolute
#print axioms GL3LLC.Full.constant_covariance
assert_no_sorry GL3LLC.Full.constant_covariance
#print axioms GL3LLC.Full.constantSection_ne
assert_no_sorry GL3LLC.Full.constantSection_ne
#print axioms GL3LLC.Full.constantSection_fixed
assert_no_sorry GL3LLC.Full.constantSection_fixed
#print axioms GL3LLC.Full.exponent_line
assert_no_sorry GL3LLC.Full.exponent_line
#print axioms GL3LLC.Full.ordered_absolute
assert_no_sorry GL3LLC.Full.ordered_absolute
#print axioms GL3LLC.Full.trivial_quotient
assert_no_sorry GL3LLC.Full.trivial_quotient
#print axioms GL3LLC.Full.determinant_quotient
assert_no_sorry GL3LLC.Full.determinant_quotient
#print axioms GL3LLC.Full.ordered_determinant
assert_no_sorry GL3LLC.Full.ordered_determinant
#print axioms GL3LLC.Full.LL_determinant
assert_no_sorry GL3LLC.Full.LL_determinant
#print axioms GL3LLC.Full.determinant_and_steinberg
assert_no_sorry GL3LLC.Full.determinant_and_steinberg
#print axioms GL3LLC.Full.LL_steinberg
assert_no_sorry GL3LLC.Full.LL_steinberg

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations ++ [
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Full.Parameter.Isomorphic.N_zero_iff,
      ``GL3LLC.Full.Parameter.Split.N_zero_iff,
      ``GL3LLC.Full.absolute_recMap]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Full.Decomposes.N_zero_iff,
      ``GL3LLC.Full.Decomposes.N_zero_three_lines,
      ``GL3LLC.Full.Decomposes.N_ne_zero_special,
      ``GL3LLC.Full.Decomposes.N_zero_two_line,
      ``GL3LLC.Full.Decomposes.N_ne_zero_special_line,
      ``GL3LLC.Full.special_N_eq_zero_iff]),
    (foundations ++ [
      ``GL3LLC.Full.block_theorem,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Full.blocks_special,
      ``GL3LLC.Full.N_zero_of_blocks_three_lines,
      ``GL3LLC.Full.N_ne_zero_of_blocks_special,
      ``GL3LLC.Full.N_zero_of_blocks_two_line,
      ``GL3LLC.Full.N_ne_zero_of_blocks_special_line,
      ``GL3LLC.Full.blocks_determinant,
      ``GL3LLC.Full.determinant_zero]),
    (foundations, [
      ``GL3LLC.Full.detLine_apply,
      ``GL3LLC.Full.detLine_smooth,
      ``GL3LLC.Full.detLine_irreducible,
      ``GL3LLC.Full.detLine_dim,
      ``GL3LLC.Full.detLine_admissible,
      ``GL3LLC.Full.detLine_scalar,
      ``GL3LLC.Full.detLine_twist_mul,
      ``GL3LLC.Full.detLine_twist,
      ``GL3LLC.Full.absolute_apply,
      ``GL3LLC.Full.halfBorel_absolute,
      ``GL3LLC.Full.constant_covariance,
      ``GL3LLC.Full.constantSection_ne,
      ``GL3LLC.Full.constantSection_fixed,
      ``GL3LLC.Full.exponent_line,
      ``GL3LLC.Full.ordered_absolute]),
    (foundations ++ [
      ``GL3LLC.Full.principal_duality], [
      ``GL3LLC.Full.trivial_quotient,
      ``GL3LLC.Full.determinant_quotient]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.vary,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.LocalWeil.ClassicalRefinement.congruence,
      ``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.teichmuller_add_error_mem_lattice_three,
      ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three], [
      ``GL3LLC.Full.ordered_determinant]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.vary,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Full.block_theorem,
      ``GL3LLC.Full.classification,
      ``GL3LLC.Full.principal_duality,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.LocalWeil.ClassicalRefinement.congruence,
      ``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.teichmuller_add_error_mem_lattice_three,
      ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three], [
      ``GL3LLC.Full.LL_determinant,
      ``GL3LLC.Full.determinant_and_steinberg]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.admissible,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.CloseFields.approximation,
      ``GL3LLC.CloseFields.deligne,
      ``GL3LLC.CloseFields.kazhdan,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
      ``GL3LLC.CubicParameter.ClassicalAdjustment.vary,
      ``GL3LLC.DeligneHenniart.permutation_line,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Full.block_theorem,
      ``GL3LLC.Full.classification,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.LocalWeil.ClassicalRefinement.congruence,
      ``GL3LLC.LocalWeil.ClassicalRefinement.exists_class,
      ``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.RankThree.Auto.central_scale,
      ``GL3LLC.RankThree.AutoClass.standardL,
      ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
      ``GL3LLC.RankThree.BH.correspondence,
      ``GL3LLC.RankThree.BH.epsilon,
      ``GL3LLC.RankThree.BH.induction_irreducible,
      ``GL3LLC.RankThree.BH.naive,
      ``GL3LLC.RankThree.BH.naive_scalar,
      ``GL3LLC.RankThree.BH.rectifier,
      ``GL3LLC.RankThree.BH.scalar,
      ``GL3LLC.RankThree.BH.twist,
      ``GL3LLC.RankThree.Division.exponent,
      ``GL3LLC.RankThree.Division.jacquet_langlands,
      ``GL3LLC.RankThree.Division.koch,
      ``GL3LLC.RankThree.division_exists,
      ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
      ``GL3LLC.RankTwo.AutoClass.standardL,
      ``GL3LLC.RankTwo.bushnell_henniart,
      ``GL3LLC.Section17ClassicalDepth.depth,
      ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.teichmuller_add_error_mem_lattice_three,
      ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three], [
      ``GL3LLC.Full.LL_steinberg])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.AffineEtale.linearIndependent_on_generators
assert_no_sorry GL3LLC.AffineEtale.linearIndependent_on_generators
#print axioms GL3LLC.AffineEtale.algHom_card_le
assert_no_sorry GL3LLC.AffineEtale.algHom_card_le
#print axioms GL3LLC.AffineEtale.fiber_card_le
assert_no_sorry GL3LLC.AffineEtale.fiber_card_le
#print axioms GL3LLC.AffineEtale.LocalCover.bijective
assert_no_sorry GL3LLC.AffineEtale.LocalCover.bijective
#print axioms GL3LLC.Fourier.RelativeBasis.specialize_X
assert_no_sorry GL3LLC.Fourier.RelativeBasis.specialize_X
#print axioms GL3LLC.Fourier.RelativeBasis.specialize_order
assert_no_sorry GL3LLC.Fourier.RelativeBasis.specialize_order
#print axioms GL3LLC.Fourier.RelativeBasis.specialize_subst
assert_no_sorry GL3LLC.Fourier.RelativeBasis.specialize_subst
#print axioms GL3LLC.Fourier.RelativeBasis.substMap_finite
assert_no_sorry GL3LLC.Fourier.RelativeBasis.substMap_finite
#print axioms GL3LLC.Fourier.RelativeBasis.substMap_etale
assert_no_sorry GL3LLC.Fourier.RelativeBasis.substMap_etale
#print axioms GL3LLC.Fourier.RelativeBasis.substMap_span
assert_no_sorry GL3LLC.Fourier.RelativeBasis.substMap_span
#print axioms GL3LLC.Fourier.RelativeBasis.invertible_degree
assert_no_sorry GL3LLC.Fourier.RelativeBasis.invertible_degree
#print axioms GL3LLC.Fourier.RelativeBasis.exists_power_mul_unit
assert_no_sorry GL3LLC.Fourier.RelativeBasis.exists_power_mul_unit
#print axioms GL3LLC.Fourier.RelativeBasis.exists_specialized_unit
assert_no_sorry GL3LLC.Fourier.RelativeBasis.exists_specialized_unit
#print axioms GL3LLC.Fourier.RelativeBasis.full_rank
assert_no_sorry GL3LLC.Fourier.RelativeBasis.full_rank
#print axioms GL3LLC.Fourier.RelativeBasis.chart_eq
assert_no_sorry GL3LLC.Fourier.RelativeBasis.chart_eq
#print axioms GL3LLC.Fourier.RelativeBasis.chart_one
assert_no_sorry GL3LLC.Fourier.RelativeBasis.chart_one
#print axioms GL3LLC.Fourier.RelativeBasis.specialize_torusMap
assert_no_sorry GL3LLC.Fourier.RelativeBasis.specialize_torusMap
#print axioms GL3LLC.Fourier.RelativeBasis.specialize_constantLaurentUnit
assert_no_sorry GL3LLC.Fourier.RelativeBasis.specialize_constantLaurentUnit
#print axioms GL3LLC.Fourier.RelativeBasis.constantLaurentUnit_baseChange
assert_no_sorry GL3LLC.Fourier.RelativeBasis.constantLaurentUnit_baseChange
#print axioms GL3LLC.Fourier.RelativeBasis.value_jet
assert_no_sorry GL3LLC.Fourier.RelativeBasis.value_jet
#print axioms GL3LLC.Fourier.RelativeBasis.diskEquiv_specialize
assert_no_sorry GL3LLC.Fourier.RelativeBasis.diskEquiv_specialize
#print axioms GL3LLC.Fourier.RelativeBasis.specialize_toDisk
assert_no_sorry GL3LLC.Fourier.RelativeBasis.specialize_toDisk
#print axioms GL3LLC.Fourier.Geometry.continuous_of_reductions
assert_no_sorry GL3LLC.Fourier.Geometry.continuous_of_reductions
#print axioms GL3LLC.AffineEtale.LocalCover.lifted
assert_no_sorry GL3LLC.AffineEtale.LocalCover.lifted
#print axioms GL3LLC.AffineEtale.LocalCover.product
assert_no_sorry GL3LLC.AffineEtale.LocalCover.product
#print axioms GL3LLC.AffineEtale.LocalCover.reciprocity
assert_no_sorry GL3LLC.AffineEtale.LocalCover.reciprocity
#print axioms GL3LLC.Fourier.RelativeBasis.transfer_germ
assert_no_sorry GL3LLC.Fourier.RelativeBasis.transfer_germ
#print axioms GL3LLC.Fourier.RelativeBasis.uniform_kummer
assert_no_sorry GL3LLC.Fourier.RelativeBasis.uniform_kummer
#print axioms GL3LLC.Fourier.RelativeBasis.germ_kummer
assert_no_sorry GL3LLC.Fourier.RelativeBasis.germ_kummer
#print axioms GL3LLC.Fourier.RelativeBasis.extend_vertical
assert_no_sorry GL3LLC.Fourier.RelativeBasis.extend_vertical
#print axioms GL3LLC.Fourier.RelativeBasis.unramified_section
assert_no_sorry GL3LLC.Fourier.RelativeBasis.unramified_section
#print axioms GL3LLC.Fourier.RelativeBasis.tame_section
assert_no_sorry GL3LLC.Fourier.RelativeBasis.tame_section
#print axioms GL3LLC.Fourier.RelativeBasis.parameter_value
assert_no_sorry GL3LLC.Fourier.RelativeBasis.parameter_value
#print axioms GL3LLC.Fourier.RelativeBasis.evaluate
assert_no_sorry GL3LLC.Fourier.RelativeBasis.evaluate
#print axioms GL3LLC.Fourier.RelativeBasis.unique
assert_no_sorry GL3LLC.Fourier.RelativeBasis.unique
#print axioms GL3LLC.Fourier.RelativeBasis.adic_unique
assert_no_sorry GL3LLC.Fourier.RelativeBasis.adic_unique
#print axioms GL3LLC.Fourier.Geometry.character_range_subset
assert_no_sorry GL3LLC.Fourier.Geometry.character_range_subset
#print axioms GL3LLC.Fourier.Geometry.affine_reduced_line
assert_no_sorry GL3LLC.Fourier.Geometry.affine_reduced_line
#print axioms GL3LLC.Fourier.RelativeBasis.evaluation_hom
assert_no_sorry GL3LLC.Fourier.RelativeBasis.evaluation_hom
#print axioms GL3LLC.Fourier.RelativeBasis.evaluate_adic
assert_no_sorry GL3LLC.Fourier.RelativeBasis.evaluate_adic
#print axioms GL3LLC.Fourier.RelativeBasis.evaluate_weil
assert_no_sorry GL3LLC.Fourier.RelativeBasis.evaluate_weil
#print axioms GL3LLC.Fourier.RelativeBasis.evaluate_reduction
assert_no_sorry GL3LLC.Fourier.RelativeBasis.evaluate_reduction
#print axioms GL3LLC.Fourier.Geometry.DetLine.evaluable
assert_no_sorry GL3LLC.Fourier.Geometry.DetLine.evaluable
#print axioms GL3LLC.Fourier.RelativeBasis.continuous_pullTorus
assert_no_sorry GL3LLC.Fourier.RelativeBasis.continuous_pullTorus
#print axioms GL3LLC.Fourier.RelativeBasis.pullTorus_rational
assert_no_sorry GL3LLC.Fourier.RelativeBasis.pullTorus_rational
#print axioms GL3LLC.Fourier.RelativeBasis.pullTorus_germ
assert_no_sorry GL3LLC.Fourier.RelativeBasis.pullTorus_germ
#print axioms GL3LLC.Fourier.RelativeBasis.adic_extend
assert_no_sorry GL3LLC.Fourier.RelativeBasis.adic_extend
#print axioms GL3LLC.Fourier.Deformation.determinant_evaluable
assert_no_sorry GL3LLC.Fourier.Deformation.determinant_evaluable
#print axioms GL3LLC.Fourier.Deformation.determinant_evaluable_all
assert_no_sorry GL3LLC.Fourier.Deformation.determinant_evaluable_all
#print axioms GL3LLC.Fourier.Deformation.epsilon_line
assert_no_sorry GL3LLC.Fourier.Deformation.epsilon_line
#print axioms GL3LLC.Fourier.Deformation.match_by_evaluation
assert_no_sorry GL3LLC.Fourier.Deformation.match_by_evaluation

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations, [
      ``GL3LLC.AffineEtale.linearIndependent_on_generators,
      ``GL3LLC.AffineEtale.algHom_card_le,
      ``GL3LLC.AffineEtale.fiber_card_le,
      ``GL3LLC.AffineEtale.LocalCover.bijective,
      ``GL3LLC.Fourier.RelativeBasis.specialize_X,
      ``GL3LLC.Fourier.RelativeBasis.specialize_order,
      ``GL3LLC.Fourier.RelativeBasis.specialize_subst,
      ``GL3LLC.Fourier.RelativeBasis.substMap_finite,
      ``GL3LLC.Fourier.RelativeBasis.substMap_etale,
      ``GL3LLC.Fourier.RelativeBasis.substMap_span,
      ``GL3LLC.Fourier.RelativeBasis.invertible_degree,
      ``GL3LLC.Fourier.RelativeBasis.exists_power_mul_unit,
      ``GL3LLC.Fourier.RelativeBasis.exists_specialized_unit,
      ``GL3LLC.Fourier.RelativeBasis.full_rank,
      ``GL3LLC.Fourier.RelativeBasis.chart_eq,
      ``GL3LLC.Fourier.RelativeBasis.chart_one,
      ``GL3LLC.Fourier.RelativeBasis.specialize_torusMap,
      ``GL3LLC.Fourier.RelativeBasis.specialize_constantLaurentUnit,
      ``GL3LLC.Fourier.RelativeBasis.constantLaurentUnit_baseChange,
      ``GL3LLC.Fourier.RelativeBasis.value_jet,
      ``GL3LLC.Fourier.RelativeBasis.diskEquiv_specialize,
      ``GL3LLC.Fourier.RelativeBasis.specialize_toDisk,
      ``GL3LLC.Fourier.Geometry.continuous_of_reductions]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective], [
      ``GL3LLC.AffineEtale.LocalCover.lifted,
      ``GL3LLC.AffineEtale.LocalCover.product]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer], [
      ``GL3LLC.AffineEtale.LocalCover.reciprocity]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_transfer], [
      ``GL3LLC.Fourier.RelativeBasis.transfer_germ]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.RelativeBasis.uniform_kummer]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.LocalWeil.inclusion_exists], [
      ``GL3LLC.Fourier.RelativeBasis.germ_kummer]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.RelativeBasis.Classical.generic_rank,
      ``GL3LLC.Fourier.RelativeBasis.Classical.purity,
      ``GL3LLC.LocalWeil.recMap], [
      ``GL3LLC.Fourier.RelativeBasis.extend_vertical]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.RelativeBasis.Classical.generic_rank,
      ``GL3LLC.Fourier.RelativeBasis.Classical.purity,
      ``GL3LLC.Fourier.RelativeBasis.Classical.trait,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.RelativeBasis.unramified_section]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.RelativeBasis.Classical.generic_rank,
      ``GL3LLC.Fourier.RelativeBasis.Classical.purity,
      ``GL3LLC.Fourier.RelativeBasis.Classical.trait,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.RelativeBasis.tame_section]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.RelativeBasis.Classical.generic_rank,
      ``GL3LLC.Fourier.RelativeBasis.Classical.purity,
      ``GL3LLC.Fourier.RelativeBasis.Classical.trait,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.RelativeBasis.parameter_value,
      ``GL3LLC.Fourier.RelativeBasis.evaluate]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists], [
      ``GL3LLC.Fourier.RelativeBasis.unique,
      ``GL3LLC.Fourier.RelativeBasis.adic_unique,
      ``GL3LLC.Fourier.Geometry.character_range_subset,
      ``GL3LLC.Fourier.Geometry.affine_reduced_line]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.Fourier.RelativeBasis.Classical.generic_rank,
      ``GL3LLC.Fourier.RelativeBasis.Classical.purity,
      ``GL3LLC.Fourier.RelativeBasis.Classical.trait,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.RelativeBasis.evaluation_hom,
      ``GL3LLC.Fourier.RelativeBasis.evaluate_adic,
      ``GL3LLC.Fourier.RelativeBasis.evaluate_weil,
      ``GL3LLC.Fourier.RelativeBasis.evaluate_reduction,
      ``GL3LLC.Fourier.Geometry.DetLine.evaluable]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists], [
      ``GL3LLC.Fourier.RelativeBasis.continuous_pullTorus,
      ``GL3LLC.Fourier.RelativeBasis.pullTorus_rational,
      ``GL3LLC.Fourier.RelativeBasis.pullTorus_germ,
      ``GL3LLC.Fourier.RelativeBasis.adic_extend]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.RelativeBasis.Classical.generic_rank,
      ``GL3LLC.Fourier.RelativeBasis.Classical.purity,
      ``GL3LLC.Fourier.RelativeBasis.Classical.trait,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.determinant_evaluable,
      ``GL3LLC.Fourier.Deformation.determinant_evaluable_all]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.RelativeBasis.Classical.generic_rank,
      ``GL3LLC.Fourier.RelativeBasis.Classical.purity,
      ``GL3LLC.Fourier.RelativeBasis.Classical.trait,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.epsilon_line]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.chebotarev,
      ``GL3LLC.AffineEtale.generic_surjective,
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation,
      ``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter,
      ``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero,
      ``GL3LLC.ClassicalInductionTransport.indRep_reindex,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.generic_inertia,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.purity,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Geometry.Classical.trait,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_det,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.RelativeBasis.Classical.generic_rank,
      ``GL3LLC.Fourier.RelativeBasis.Classical.purity,
      ``GL3LLC.Fourier.RelativeBasis.Classical.trait,
      ``GL3LLC.Fourier.abbes_saito,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.GodementJacquet.central,
      ``GL3LLC.GodementJacquet.epsilon_iso,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_additive_scale,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.finite_reciprocity,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.recMap_transfer,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.Section17ClassicalDepth.swanConductor,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.explicit_residue,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Deformation.match_by_evaluation])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.Fourier.polynomialEval_injective
assert_no_sorry GL3LLC.Fourier.polynomialEval_injective
#print axioms GL3LLC.Fourier.polynomialUnit_mul
assert_no_sorry GL3LLC.Fourier.polynomialUnit_mul
#print axioms GL3LLC.Fourier.polynomialUnit_X
assert_no_sorry GL3LLC.Fourier.polynomialUnit_X
#print axioms GL3LLC.Fourier.polynomialUnit_C
assert_no_sorry GL3LLC.Fourier.polynomialUnit_C
#print axioms GL3LLC.Fourier.criticalFactors_spec
assert_no_sorry GL3LLC.Fourier.criticalFactors_spec
#print axioms GL3LLC.Fourier.mem_criticalFactors_iff
assert_no_sorry GL3LLC.Fourier.mem_criticalFactors_iff
#print axioms GL3LLC.Fourier.polynomial_factorization
assert_no_sorry GL3LLC.Fourier.polynomial_factorization
#print axioms GL3LLC.Fourier.criticalProduct_eq
assert_no_sorry GL3LLC.Fourier.criticalProduct_eq
#print axioms GL3LLC.Fourier.critical_derivative_spec
assert_no_sorry GL3LLC.Fourier.critical_derivative_spec
#print axioms GL3LLC.Fourier.criticalProduct_derivative
assert_no_sorry GL3LLC.Fourier.criticalProduct_derivative
#print axioms GL3LLC.Fourier.derivative_ratio
assert_no_sorry GL3LLC.Fourier.derivative_ratio
#print axioms GL3LLC.Fourier.cycleEquiv_coeff
assert_no_sorry GL3LLC.Fourier.cycleEquiv_coeff
#print axioms GL3LLC.Fourier.cycleEquiv_normalized
assert_no_sorry GL3LLC.Fourier.cycleEquiv_normalized
#print axioms GL3LLC.Fourier.cycleEquiv_symm
assert_no_sorry GL3LLC.Fourier.cycleEquiv_symm
#print axioms GL3LLC.Fourier.polynomialUnit_coeff
assert_no_sorry GL3LLC.Fourier.polynomialUnit_coeff
#print axioms GL3LLC.Fourier.polynomialUnit_cycleEquiv
assert_no_sorry GL3LLC.Fourier.polynomialUnit_cycleEquiv
#print axioms GL3LLC.Fourier.cycleTrace_eq
assert_no_sorry GL3LLC.Fourier.cycleTrace_eq
#print axioms GL3LLC.Fourier.cycleTrace_eq_criticalProduct
assert_no_sorry GL3LLC.Fourier.cycleTrace_eq_criticalProduct
#print axioms GL3LLC.Fourier.RayLine.extend
assert_no_sorry GL3LLC.Fourier.RayLine.extend
#print axioms GL3LLC.Fourier.RayLine.monic_trace
assert_no_sorry GL3LLC.Fourier.RayLine.monic_trace
#print axioms GL3LLC.Fourier.RayLine.scalar_eq
assert_no_sorry GL3LLC.Fourier.RayLine.scalar_eq
#print axioms GL3LLC.Fourier.RayLine.cycle_formula
assert_no_sorry GL3LLC.Fourier.RayLine.cycle_formula
#print axioms GL3LLC.Fourier.RayLine.minus_one
assert_no_sorry GL3LLC.Fourier.RayLine.minus_one
#print axioms GL3LLC.Fourier.exact_det
assert_no_sorry GL3LLC.Fourier.exact_det
#print axioms GL3LLC.Fourier.inertiaMap_comm
assert_no_sorry GL3LLC.Fourier.inertiaMap_comm
#print axioms GL3LLC.Fourier.inertiaMap_surjective
assert_no_sorry GL3LLC.Fourier.inertiaMap_surjective
#print axioms GL3LLC.Fourier.inertiaFixed_exact
assert_no_sorry GL3LLC.Fourier.inertiaFixed_exact
#print axioms GL3LLC.Fourier.inertiaFixed_det
assert_no_sorry GL3LLC.Fourier.inertiaFixed_det
#print axioms GL3LLC.Fourier.Short.virtualClass_eq
assert_no_sorry GL3LLC.Fourier.Short.virtualClass_eq
#print axioms GL3LLC.Fourier.virtualClass_iso
assert_no_sorry GL3LLC.Fourier.virtualClass_iso
#print axioms GL3LLC.Fourier.virtualLift_class
assert_no_sorry GL3LLC.Fourier.virtualLift_class
#print axioms GL3LLC.Fourier.virtualLift_sub
assert_no_sorry GL3LLC.Fourier.virtualLift_sub
#print axioms GL3LLC.Fourier.virtualLift_unique
assert_no_sorry GL3LLC.Fourier.virtualLift_unique
#print axioms GL3LLC.Fourier.existsUnique_virtualLift
assert_no_sorry GL3LLC.Fourier.existsUnique_virtualLift
#print axioms GL3LLC.FourierNewton.inverse_root_tuple
assert_no_sorry GL3LLC.FourierNewton.inverse_root_tuple
#print axioms GL3LLC.FourierNewton.sum_roots_phase_of_splits
assert_no_sorry GL3LLC.FourierNewton.sum_roots_phase_of_splits
#print axioms GL3LLC.FourierNewton.sum_roots_phase
assert_no_sorry GL3LLC.FourierNewton.sum_roots_phase
#print axioms GL3LLC.Fourier.PolynomialStalk.poly_top
assert_no_sorry GL3LLC.Fourier.PolynomialStalk.poly_top
#print axioms GL3LLC.Fourier.PolynomialStalk.poly_degree
assert_no_sorry GL3LLC.Fourier.PolynomialStalk.poly_degree
#print axioms GL3LLC.Fourier.PolynomialStalk.poly_zero
assert_no_sorry GL3LLC.Fourier.PolynomialStalk.poly_zero
#print axioms GL3LLC.Fourier.ResidueBlock.cyc_zero
assert_no_sorry GL3LLC.Fourier.ResidueBlock.cyc_zero
#print axioms GL3LLC.Fourier.ResidueBlock.cyc_succ
assert_no_sorry GL3LLC.Fourier.ResidueBlock.cyc_succ
#print axioms GL3LLC.Fourier.ResidueBlock.det_cyc
assert_no_sorry GL3LLC.Fourier.ResidueBlock.det_cyc
#print axioms GL3LLC.Fourier.ResidueBlock.det_neg_cyc
assert_no_sorry GL3LLC.Fourier.ResidueBlock.det_neg_cyc
#print axioms GL3LLC.Fourier.ResidueBlock.det_cyc_ne_zero
assert_no_sorry GL3LLC.Fourier.ResidueBlock.det_cyc_ne_zero
#print axioms GL3LLC.Fourier.ResidueBlock.det_cyc_smul_div
assert_no_sorry GL3LLC.Fourier.ResidueBlock.det_cyc_smul_div
#print axioms GL3LLC.Fourier.ResidueBlock.det_cyc_ratio
assert_no_sorry GL3LLC.Fourier.ResidueBlock.det_cyc_ratio
#print axioms GL3LLC.Fourier.Geometry.upper_mem_wild
assert_no_sorry GL3LLC.Fourier.Geometry.upper_mem_wild
#print axioms GL3LLC.Fourier.Geometry.affineKernel_sw_le
assert_no_sorry GL3LLC.Fourier.Geometry.affineKernel_sw_le
#print axioms GL3LLC.Fourier.PolynomialStalk.Q_ne_zero
assert_no_sorry GL3LLC.Fourier.PolynomialStalk.Q_ne_zero
#print axioms GL3LLC.Fourier.PolynomialStalk.dimension
assert_no_sorry GL3LLC.Fourier.PolynomialStalk.dimension
#print axioms GL3LLC.Fourier.PolynomialStalk.determinant_sum
assert_no_sorry GL3LLC.Fourier.PolynomialStalk.determinant_sum
#print axioms GL3LLC.Fourier.PolynomialStalk.ratio
assert_no_sorry GL3LLC.Fourier.PolynomialStalk.ratio
#print axioms GL3LLC.Fourier.PolynomialStalk.polynomial
assert_no_sorry GL3LLC.Fourier.PolynomialStalk.polynomial
#print axioms GL3LLC.Fourier.PolynomialStalk.linear
assert_no_sorry GL3LLC.Fourier.PolynomialStalk.linear
#print axioms GL3LLC.Fourier.Geometry.Piece.no_wild_fixed
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.no_wild_fixed
#print axioms GL3LLC.Fourier.Geometry.Piece.no_wild_coinvariants
assert_no_sorry GL3LLC.Fourier.Geometry.Piece.no_wild_coinvariants
#print axioms GL3LLC.Fourier.Geometry.Germ.Wild.coinvariants
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.Wild.coinvariants
#print axioms GL3LLC.Fourier.Geometry.first_twisted_spec
assert_no_sorry GL3LLC.Fourier.Geometry.first_twisted_spec
#print axioms GL3LLC.Fourier.Geometry.first_wild
assert_no_sorry GL3LLC.Fourier.Geometry.first_wild
#print axioms GL3LLC.Fourier.Geometry.second_twisted_spec
assert_no_sorry GL3LLC.Fourier.Geometry.second_twisted_spec
#print axioms GL3LLC.Fourier.Geometry.second_wild
assert_no_sorry GL3LLC.Fourier.Geometry.second_wild
#print axioms GL3LLC.Fourier.Geometry.first_wild_family
assert_no_sorry GL3LLC.Fourier.Geometry.first_wild_family
#print axioms GL3LLC.Fourier.Geometry.second_wild_family
assert_no_sorry GL3LLC.Fourier.Geometry.second_wild_family

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations, [
      ``GL3LLC.Fourier.polynomialEval_injective,
      ``GL3LLC.Fourier.polynomialUnit_mul,
      ``GL3LLC.Fourier.polynomialUnit_X,
      ``GL3LLC.Fourier.polynomialUnit_C,
      ``GL3LLC.Fourier.criticalFactors_spec,
      ``GL3LLC.Fourier.mem_criticalFactors_iff,
      ``GL3LLC.Fourier.polynomial_factorization,
      ``GL3LLC.Fourier.criticalProduct_eq,
      ``GL3LLC.Fourier.critical_derivative_spec,
      ``GL3LLC.Fourier.criticalProduct_derivative,
      ``GL3LLC.Fourier.derivative_ratio,
      ``GL3LLC.Fourier.cycleEquiv_coeff,
      ``GL3LLC.Fourier.cycleEquiv_normalized,
      ``GL3LLC.Fourier.cycleEquiv_symm,
      ``GL3LLC.Fourier.polynomialUnit_coeff,
      ``GL3LLC.Fourier.polynomialUnit_cycleEquiv,
      ``GL3LLC.Fourier.cycleTrace_eq,
      ``GL3LLC.Fourier.cycleTrace_eq_criticalProduct,
      ``GL3LLC.Fourier.RayLine.extend,
      ``GL3LLC.Fourier.RayLine.monic_trace,
      ``GL3LLC.Fourier.RayLine.scalar_eq,
      ``GL3LLC.Fourier.RayLine.cycle_formula,
      ``GL3LLC.Fourier.RayLine.minus_one,
      ``GL3LLC.Fourier.exact_det,
      ``GL3LLC.Fourier.inertiaMap_comm,
      ``GL3LLC.Fourier.inertiaMap_surjective,
      ``GL3LLC.Fourier.inertiaFixed_exact,
      ``GL3LLC.Fourier.inertiaFixed_det,
      ``GL3LLC.Fourier.Short.virtualClass_eq,
      ``GL3LLC.Fourier.virtualClass_iso,
      ``GL3LLC.Fourier.virtualLift_class,
      ``GL3LLC.Fourier.virtualLift_sub,
      ``GL3LLC.Fourier.virtualLift_unique,
      ``GL3LLC.Fourier.existsUnique_virtualLift,
      ``GL3LLC.FourierNewton.inverse_root_tuple,
      ``GL3LLC.FourierNewton.sum_roots_phase_of_splits,
      ``GL3LLC.FourierNewton.sum_roots_phase,
      ``GL3LLC.Fourier.PolynomialStalk.poly_top,
      ``GL3LLC.Fourier.PolynomialStalk.poly_degree,
      ``GL3LLC.Fourier.PolynomialStalk.poly_zero,
      ``GL3LLC.Fourier.ResidueBlock.cyc_zero,
      ``GL3LLC.Fourier.ResidueBlock.cyc_succ,
      ``GL3LLC.Fourier.ResidueBlock.det_cyc,
      ``GL3LLC.Fourier.ResidueBlock.det_neg_cyc,
      ``GL3LLC.Fourier.ResidueBlock.det_cyc_ne_zero,
      ``GL3LLC.Fourier.ResidueBlock.det_cyc_smul_div,
      ``GL3LLC.Fourier.ResidueBlock.det_cyc_ratio,
      ``GL3LLC.Fourier.Geometry.upper_mem_wild,
      ``GL3LLC.Fourier.Geometry.affineKernel_sw_le]),
    (foundations ++ [
      ``GL3LLC.Fourier.PolynomialStalk.Classical.compact], [
      ``GL3LLC.Fourier.PolynomialStalk.Q_ne_zero]),
    (foundations ++ [
      ``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak_eq,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.compact,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.gos,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.vanish], [
      ``GL3LLC.Fourier.PolynomialStalk.dimension]),
    (foundations ++ [
      ``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak_eq,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.compact,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.euler,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.gos,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.vanish], [
      ``GL3LLC.Fourier.PolynomialStalk.determinant_sum,
      ``GL3LLC.Fourier.PolynomialStalk.ratio,
      ``GL3LLC.Fourier.PolynomialStalk.polynomial]),
    (foundations ++ [
      ``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak_eq,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.compact,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.euler,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.gos,
      ``GL3LLC.Fourier.PolynomialStalk.Classical.vanish,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.PolynomialStalk.linear]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.last_jump], [
      ``GL3LLC.Fourier.Geometry.Piece.no_wild_fixed,
      ``GL3LLC.Fourier.Geometry.Piece.no_wild_coinvariants,
      ``GL3LLC.Fourier.Geometry.Germ.Wild.coinvariants]),
    (foundations ++ [
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.first_twisted_spec,
      ``GL3LLC.Fourier.Geometry.first_wild]),
    (foundations ++ [
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Geometry.second_twisted_spec,
      ``GL3LLC.Fourier.Geometry.second_wild]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.first_wild_family]),
    (foundations ++ [
      ``GL3LLC.AffineEtale.path_exists,
      ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
      ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
      ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
      ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
      ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
      ``GL3LLC.DeligneHenniart.tame_tensor,
      ``GL3LLC.Fourier.Geometry.Classical.coeff,
      ``GL3LLC.Fourier.Geometry.Classical.compact,
      ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
      ``GL3LLC.Fourier.Geometry.Classical.finite_image,
      ``GL3LLC.Fourier.Geometry.Classical.katz,
      ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
      ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
      ``GL3LLC.Fourier.Geometry.Classical.stationary,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Fourier.bh_induction,
      ``GL3LLC.Fourier.hasseDavenportLift,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_finite,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.epsilon_iso,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.line_induction,
      ``GL3LLC.LocalWeil.open_normal_field,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_conjugation,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity,
      ``GL3LLC.LocalWeil.tame_quotient,
      ``GL3LLC.LocalWeil.vector_induction,
      ``GL3LLC.LocalWeil.wild_projection,
      ``GL3LLC.WittPolar.artinSchreierWitt,
      ``GL3LLC.WittPolar.ghost_residue], [
      ``GL3LLC.Fourier.Geometry.second_wild_family])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

#print axioms GL3LLC.Fourier.exists_short_of_not_irreducible
assert_no_sorry GL3LLC.Fourier.exists_short_of_not_irreducible
#print axioms GL3LLC.Fourier.simple_induction
assert_no_sorry GL3LLC.Fourier.simple_induction
#print axioms GL3LLC.Fourier.branchPolynomial_zero
assert_no_sorry GL3LLC.Fourier.branchPolynomial_zero
#print axioms GL3LLC.Fourier.branchPolynomial_derivative
assert_no_sorry GL3LLC.Fourier.branchPolynomial_derivative
#print axioms GL3LLC.Fourier.critical_root_ne_zero
assert_no_sorry GL3LLC.Fourier.critical_root_ne_zero
#print axioms GL3LLC.Fourier.rootMultiplicity_map_eq_criticalMultiplicity
assert_no_sorry GL3LLC.Fourier.rootMultiplicity_map_eq_criticalMultiplicity
#print axioms GL3LLC.Fourier.polynomialEval_order
assert_no_sorry GL3LLC.Fourier.polynomialEval_order
#print axioms GL3LLC.Fourier.polynomialEval_derivative
assert_no_sorry GL3LLC.Fourier.polynomialEval_derivative
#print axioms GL3LLC.Fourier.polynomialEval_order_pos
assert_no_sorry GL3LLC.Fourier.polynomialEval_order_pos
#print axioms GL3LLC.Fourier.critical_polynomial_order
assert_no_sorry GL3LLC.Fourier.critical_polynomial_order
#print axioms GL3LLC.Fourier.critical_order
assert_no_sorry GL3LLC.Fourier.critical_order
#print axioms GL3LLC.Fourier.critical_order_bounds
assert_no_sorry GL3LLC.Fourier.critical_order_bounds
#print axioms GL3LLC.Fourier.critical_order_adjoinRoot
assert_no_sorry GL3LLC.Fourier.critical_order_adjoinRoot
#print axioms GL3LLC.Fourier.Invariants.determinant_iso
assert_no_sorry GL3LLC.Fourier.Invariants.determinant_iso
#print axioms GL3LLC.Fourier.transform_zero_det_tame
assert_no_sorry GL3LLC.Fourier.transform_zero_det_tame
#print axioms GL3LLC.Fourier.Invariants.numerical_exact
assert_no_sorry GL3LLC.Fourier.Invariants.numerical_exact
#print axioms GL3LLC.Fourier.Invariants.numerical_ne_zero
assert_no_sorry GL3LLC.Fourier.Invariants.numerical_ne_zero
#print axioms GL3LLC.Fourier.Invariants.det_exact
assert_no_sorry GL3LLC.Fourier.Invariants.det_exact
#print axioms GL3LLC.Fourier.Invariants.D_exact
assert_no_sorry GL3LLC.Fourier.Invariants.D_exact
#print axioms GL3LLC.Fourier.Invariants.Phi_det
assert_no_sorry GL3LLC.Fourier.Invariants.Phi_det
#print axioms GL3LLC.Fourier.Invariants.Phi_exact
assert_no_sorry GL3LLC.Fourier.Invariants.Phi_exact
#print axioms GL3LLC.Fourier.Invariants.E_exact
assert_no_sorry GL3LLC.Fourier.Invariants.E_exact
#print axioms GL3LLC.Fourier.Invariants.det_from_twist
assert_no_sorry GL3LLC.Fourier.Invariants.det_from_twist
#print axioms GL3LLC.Fourier.Invariants.D_simple
assert_no_sorry GL3LLC.Fourier.Invariants.D_simple
#print axioms GL3LLC.Fourier.Invariants.Phi_simple
assert_no_sorry GL3LLC.Fourier.Invariants.Phi_simple
#print axioms GL3LLC.Fourier.Invariants.D_induced
assert_no_sorry GL3LLC.Fourier.Invariants.D_induced
#print axioms GL3LLC.Fourier.Invariants.Phi_induced
assert_no_sorry GL3LLC.Fourier.Invariants.Phi_induced
#print axioms GL3LLC.Fourier.Invariants.multiplicativity
assert_no_sorry GL3LLC.Fourier.Invariants.multiplicativity
#print axioms GL3LLC.Fourier.Invariants.quotient_class
assert_no_sorry GL3LLC.Fourier.Invariants.quotient_class
#print axioms GL3LLC.Fourier.Invariants.quotient_diff
assert_no_sorry GL3LLC.Fourier.Invariants.quotient_diff
#print axioms GL3LLC.Fourier.Invariants.det_tame
assert_no_sorry GL3LLC.Fourier.Invariants.det_tame
#print axioms GL3LLC.Fourier.Invariants.restore
assert_no_sorry GL3LLC.Fourier.Invariants.restore

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let checks := [
    (foundations, [
      ``GL3LLC.Fourier.exists_short_of_not_irreducible,
      ``GL3LLC.Fourier.simple_induction,
      ``GL3LLC.Fourier.branchPolynomial_zero,
      ``GL3LLC.Fourier.branchPolynomial_derivative,
      ``GL3LLC.Fourier.critical_root_ne_zero,
      ``GL3LLC.Fourier.rootMultiplicity_map_eq_criticalMultiplicity,
      ``GL3LLC.Fourier.polynomialEval_order,
      ``GL3LLC.Fourier.polynomialEval_derivative,
      ``GL3LLC.Fourier.polynomialEval_order_pos,
      ``GL3LLC.Fourier.critical_polynomial_order,
      ``GL3LLC.Fourier.critical_order,
      ``GL3LLC.Fourier.critical_order_bounds,
      ``GL3LLC.Fourier.critical_order_adjoinRoot,
      ``GL3LLC.Fourier.Invariants.determinant_iso]),
    (foundations ++ [
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.transform_zero_det_tame]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.epsilon_exact,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central], [
      ``GL3LLC.Fourier.Invariants.numerical_exact]),
    (foundations ++ [
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central], [
      ``GL3LLC.Fourier.Invariants.numerical_ne_zero]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.exact_stalk,
      ``GL3LLC.Fourier.Laumon.cycles], [
      ``GL3LLC.Fourier.Invariants.det_exact]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.exact_stalk,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.D_exact]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.rank,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.Phi_det]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.exact_stalk,
      ``GL3LLC.Fourier.Invariants.Classical.rank,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.Phi_exact]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.epsilon_exact,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.E_exact]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.constant_twist,
      ``GL3LLC.Fourier.Laumon.cycles], [
      ``GL3LLC.Fourier.Invariants.det_from_twist]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.constant_twist,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.D_simple]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.constant_twist,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.Phi_simple]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.constant_twist,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.D_induced]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.constant_twist,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.inclusion_exists,
      ``GL3LLC.LocalWeil.projection_surjective,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.recMap_inclusion,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.Phi_induced]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.exact_stalk,
      ``GL3LLC.Fourier.Invariants.Classical.rank,
      ``GL3LLC.Fourier.Invariants.epsilon_exact,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.multiplicativity,
      ``GL3LLC.Fourier.Invariants.quotient_class,
      ``GL3LLC.Fourier.Invariants.quotient_diff]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.constant_twist,
      ``GL3LLC.Fourier.Invariants.Classical.exact_stalk,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_equivalence,
      ``GL3LLC.Fourier.Laumon.cycles_monodromy,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.last_jump,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.det_tame]),
    (foundations ++ [
      ``GL3LLC.Fourier.Invariants.Classical.constant_twist,
      ``GL3LLC.Fourier.Invariants.Classical.rank,
      ``GL3LLC.Fourier.Laumon.cycles,
      ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
      ``GL3LLC.Full.artin_lines,
      ``GL3LLC.LocalWeil.artinConductor,
      ``GL3LLC.LocalWeil.central,
      ``GL3LLC.LocalWeil.central_unramified,
      ``GL3LLC.LocalWeil.frobenius_degree,
      ``GL3LLC.LocalWeil.recMap,
      ``GL3LLC.LocalWeil.reciprocity], [
      ``GL3LLC.Fourier.Invariants.restore])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl}"

/-!
## Stationary phase and finite coefficients

Check each result against its permitted classical inputs. In particular
the independent determinant proof must avoid Laumon 3.5.1.1.
-/

#print axioms GL3LLC.Fourier.ActionBlock.det_eq_of_moments
assert_no_sorry GL3LLC.Fourier.ActionBlock.det_eq_of_moments
#print axioms GL3LLC.Fourier.trivialObject_rank
assert_no_sorry GL3LLC.Fourier.trivialObject_rank
#print axioms GL3LLC.Fourier.branchInd_rank
assert_no_sorry GL3LLC.Fourier.branchInd_rank
#print axioms GL3LLC.Fourier.induced_tower_one
assert_no_sorry GL3LLC.Fourier.induced_tower_one
#print axioms GL3LLC.Fourier.substitutionObject_coordinate
assert_no_sorry GL3LLC.Fourier.substitutionObject_coordinate
#print axioms GL3LLC.Fourier.substitutionD_object
assert_no_sorry GL3LLC.Fourier.substitutionD_object
#print axioms GL3LLC.Fourier.substitutionD_coordinate
assert_no_sorry GL3LLC.Fourier.substitutionD_coordinate
#print axioms GL3LLC.Fourier.substitutionD_polynomial_approx
assert_no_sorry GL3LLC.Fourier.substitutionD_polynomial_approx
#print axioms GL3LLC.Fourier.Stationary.Orbit.invertible
assert_no_sorry GL3LLC.Fourier.Stationary.Orbit.invertible
#print axioms GL3LLC.Fourier.Stationary.Orbit.frobenius_ratio
assert_no_sorry GL3LLC.Fourier.Stationary.Orbit.frobenius_ratio
#print axioms GL3LLC.Fourier.Stationary.Place.rank_difference
assert_no_sorry GL3LLC.Fourier.Stationary.Place.rank_difference
#print axioms GL3LLC.Fourier.Stationary.Place.value_ratio
assert_no_sorry GL3LLC.Fourier.Stationary.Place.value_ratio
#print axioms GL3LLC.Fourier.Stationary.Place.factor_ratio
assert_no_sorry GL3LLC.Fourier.Stationary.Place.factor_ratio
#print axioms GL3LLC.Fourier.Stationary.product_ratio
assert_no_sorry GL3LLC.Fourier.Stationary.product_ratio
#print axioms GL3LLC.Fourier.Stationary.identity_coordinate
assert_no_sorry GL3LLC.Fourier.Stationary.identity_coordinate
#print axioms GL3LLC.Fourier.Stationary.at_infinity
assert_no_sorry GL3LLC.Fourier.Stationary.at_infinity
#print axioms GL3LLC.Fourier.Stationary.minus_one
assert_no_sorry GL3LLC.Fourier.Stationary.minus_one
#print axioms GL3LLC.Fourier.Stationary.stationary_ratio
assert_no_sorry GL3LLC.Fourier.Stationary.stationary_ratio
#print axioms GL3LLC.Fourier.Stationary.linear_stalk
assert_no_sorry GL3LLC.Fourier.Stationary.linear_stalk
#print axioms GL3LLC.Fourier.Stationary.linear_bridge
assert_no_sorry GL3LLC.Fourier.Stationary.linear_bridge
#print axioms GL3LLC.Fourier.Stationary.polynomial_fourier
assert_no_sorry GL3LLC.Fourier.Stationary.polynomial_fourier
#print axioms GL3LLC.Fourier.Stationary.formal_fourier
assert_no_sorry GL3LLC.Fourier.Stationary.formal_fourier
#print axioms GL3LLC.Fourier.Stationary.total_compatibility
assert_no_sorry GL3LLC.Fourier.Stationary.total_compatibility
#print axioms GL3LLC.Fourier.Stationary.uniformizer_change
assert_no_sorry GL3LLC.Fourier.Stationary.uniformizer_change
#print axioms GL3LLC.Fourier.Stationary.trace_constant_dt
assert_no_sorry GL3LLC.Fourier.Stationary.trace_constant_dt
#print axioms GL3LLC.Fourier.Stationary.Residue.fixed_det
assert_no_sorry GL3LLC.Fourier.Stationary.Residue.fixed_det
#print axioms GL3LLC.Fourier.Stationary.Residue.phi_push
assert_no_sorry GL3LLC.Fourier.Stationary.Residue.phi_push
#print axioms GL3LLC.Fourier.Stationary.Residue.e_push
assert_no_sorry GL3LLC.Fourier.Stationary.Residue.e_push
#print axioms GL3LLC.Fourier.Stationary.Residue.compatibility
assert_no_sorry GL3LLC.Fourier.Stationary.Residue.compatibility
#print axioms GL3LLC.Fourier.Stationary.Tower.derivative
assert_no_sorry GL3LLC.Fourier.Stationary.Tower.derivative
#print axioms GL3LLC.Fourier.Stationary.induction_virtual
assert_no_sorry GL3LLC.Fourier.Stationary.induction_virtual
#print axioms GL3LLC.Fourier.Stationary.induction_compatibility
assert_no_sorry GL3LLC.Fourier.Stationary.induction_compatibility
#print axioms GL3LLC.Fourier.Stationary.line_identity
assert_no_sorry GL3LLC.Fourier.Stationary.line_identity
#print axioms GL3LLC.Fourier.Stationary.trivial_quotient
assert_no_sorry GL3LLC.Fourier.Stationary.trivial_quotient
#print axioms GL3LLC.Fourier.Stationary.kernel
assert_no_sorry GL3LLC.Fourier.Stationary.kernel
#print axioms GL3LLC.Fourier.Stationary.finite_identity
assert_no_sorry GL3LLC.Fourier.Stationary.finite_identity
#print axioms GL3LLC.Fourier.Stationary.phi_numerical
assert_no_sorry GL3LLC.Fourier.Stationary.phi_numerical
#print axioms GL3LLC.Fourier.Stationary.determinant_epsilon
assert_no_sorry GL3LLC.Fourier.Stationary.determinant_epsilon
#print axioms GL3LLC.Fourier.Stationary.determinant_epsilon_three
assert_no_sorry GL3LLC.Fourier.Stationary.determinant_epsilon_three
#print axioms GL3LLC.Fourier.Geometry.Germ.Wild.average
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.Wild.average
#print axioms GL3LLC.Fourier.Geometry.Germ.Wild.reduction
assert_no_sorry GL3LLC.Fourier.Geometry.Germ.Wild.reduction
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.closed_point
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.closed_point
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.kernel_cube
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.kernel_cube
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.wildAction_trace
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.wildAction_trace
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.Window.exact
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.Window.exact
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.detection
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.detection
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.top_zero
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.top_zero
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.free_and_change
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.free_and_change
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.first_input
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.first_input
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.second_input
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.second_input
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.first
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.first
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.second
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.second
#print axioms GL3LLC.Fourier.Geometry.three_power_kernel
assert_no_sorry GL3LLC.Fourier.Geometry.three_power_kernel
#print axioms GL3LLC.Fourier.Geometry.reduce_wild
assert_no_sorry GL3LLC.Fourier.Geometry.reduce_wild
#print axioms GL3LLC.Fourier.Geometry.reduce_swan
assert_no_sorry GL3LLC.Fourier.Geometry.reduce_swan
#print axioms GL3LLC.Fourier.Geometry.reduce_preserves_swan
assert_no_sorry GL3LLC.Fourier.Geometry.reduce_preserves_swan
#print axioms GL3LLC.Fourier.Geometry.reduce_three_power
assert_no_sorry GL3LLC.Fourier.Geometry.reduce_three_power
#print axioms GL3LLC.Fourier.Geometry.wild_character_reduction
assert_no_sorry GL3LLC.Fourier.Geometry.wild_character_reduction
#print axioms GL3LLC.Fourier.Geometry.wild_swan_reduction
assert_no_sorry GL3LLC.Fourier.Geometry.wild_swan_reduction
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.vanishing
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.vanishing
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.concentrated
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.concentrated
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.relative
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.relative
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.first_relative
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.first_relative
#print axioms GL3LLC.Fourier.Geometry.CoefficientStalk.second_relative
assert_no_sorry GL3LLC.Fourier.Geometry.CoefficientStalk.second_relative

run_cmd do
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  let kernel_cubeInputs := foundations ++ [
    ``GL3LLC.LocalWeil.recMap]
  let averageInputs := foundations ++ [
    ``GL3LLC.LocalWeil.artinConductor,
    ``GL3LLC.LocalWeil.last_jump,
    ``GL3LLC.LocalWeil.wild_projection]
  let detectionInputs := foundations ++ [
    ``GL3LLC.Fourier.Geometry.Classical.coeff,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.Hc,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.support]
  let reduce_wildInputs := foundations ++ [
    ``GL3LLC.LocalWeil.recMap,
    ``GL3LLC.LocalWeil.reciprocity,
    ``GL3LLC.LocalWeil.wild_projection]
  let fixed_detInputs := foundations ++ [
    ``GL3LLC.Fourier.Stationary.Residue.fixed_orbit,
    ``GL3LLC.Fourier.Stationary.Residue.push,
    ``GL3LLC.LocalWeil.recMap,
    ``GL3LLC.LocalWeil.reciprocity]
  let wildAction_traceInputs := foundations ++ [
    ``GL3LLC.AffineEtale.path_exists,
    ``GL3LLC.Fourier.Geometry.Classical.coeff,
    ``GL3LLC.LocalWeil.recMap,
    ``GL3LLC.LocalWeil.reciprocity]
  let induced_tower_oneInputs := foundations ++ [
    ``GL3LLC.LocalWeil.inclusion_exists,
    ``GL3LLC.LocalWeil.projection_surjective,
    ``GL3LLC.LocalWeil.recMap,
    ``GL3LLC.LocalWeil.recMap_inclusion,
    ``GL3LLC.LocalWeil.reciprocity]
  let substitutionD_objectInputs := induced_tower_oneInputs ++ [
    ``GL3LLC.Fourier.Invariants.Classical.constant_twist,
    ``GL3LLC.Fourier.Laumon.cycles]
  let e_pushInputs := fixed_detInputs ++ [
    ``GL3LLC.Fourier.Stationary.Residue.epsilon_zero,
    ``GL3LLC.LocalWeil.artinConductor,
    ``GL3LLC.LocalWeil.central]
  let trivialObject_rankInputs := foundations ++ [
    ``GL3LLC.Fourier.Invariants.Classical.rank,
    ``GL3LLC.Fourier.Laumon.cycles,
    ``GL3LLC.Full.artin_lines,
    ``GL3LLC.LocalWeil.artinConductor,
    ``GL3LLC.LocalWeil.central,
    ``GL3LLC.LocalWeil.frobenius_degree,
    ``GL3LLC.LocalWeil.recMap,
    ``GL3LLC.LocalWeil.reciprocity]
  let substitutionD_coordinateInputs := substitutionD_objectInputs ++ [
    ``GL3LLC.Fourier.Invariants.Classical.exact_stalk]
  let reduce_swanInputs := averageInputs ++ [
    ``GL3LLC.Full.artin_lines,
    ``GL3LLC.LocalWeil.central,
    ``GL3LLC.LocalWeil.frobenius_degree,
    ``GL3LLC.LocalWeil.recMap,
    ``GL3LLC.LocalWeil.reciprocity]
  let at_infinityInputs := foundations ++ [
    ``GL3LLC.Fourier.Laumon.cycles,
    ``GL3LLC.Fourier.Stationary.Geometric.branch,
    ``GL3LLC.Fourier.Stationary.Geometric.generic,
    ``GL3LLC.Fourier.Stationary.Geometric.localization,
    ``GL3LLC.Fourier.Stationary.Geometric.stationary,
    ``GL3LLC.LocalWeil.inclusion_exists,
    ``GL3LLC.LocalWeil.projection_surjective,
    ``GL3LLC.LocalWeil.recMap,
    ``GL3LLC.LocalWeil.reciprocity]
  let identity_coordinateInputs := substitutionD_coordinateInputs ++ [
    ``GL3LLC.LocalWeil.frobenius_degree,
    ``GL3LLC.LocalWeil.recMap_transfer]
  let top_zeroInputs := wildAction_traceInputs ++ averageInputs ++ [
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.Hc,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.support,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.top,
    ``GL3LLC.WittPolar.artinSchreierWitt,
    ``GL3LLC.WittPolar.ghost_residue]
  let free_and_changeInputs := top_zeroInputs ++ [
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.perfect,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.sections]
  let concentratedInputs := free_and_changeInputs ++ [
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.above_curve]
  let phi_pushInputs := trivialObject_rankInputs ++ [
    ``GL3LLC.Fourier.Invariants.Classical.constant_twist,
    ``GL3LLC.Fourier.Invariants.Classical.exact_stalk,
    ``GL3LLC.Fourier.Laumon.cycles_equivalence,
    ``GL3LLC.Fourier.Laumon.cycles_monodromy,
    ``GL3LLC.Fourier.Stationary.Residue.cycles_orbit,
    ``GL3LLC.Fourier.Stationary.Residue.push,
    ``GL3LLC.LocalWeil.central_unramified,
    ``GL3LLC.LocalWeil.last_jump]
  let relativeInputs := concentratedInputs ++ [
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.stable_lattice]
  let second_inputInputs := free_and_changeInputs ++ reduce_swanInputs ++ [
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.stable_lattice]
  let compatibilityInputs := phi_pushInputs ++ [
    ``GL3LLC.Fourier.Invariants.epsilon_exact,
    ``GL3LLC.Fourier.Stationary.Residue.epsilon_zero,
    ``GL3LLC.Fourier.Stationary.Residue.fixed_orbit]
  let branchInd_rankInputs := trivialObject_rankInputs ++ induced_tower_oneInputs ++ [
    ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
    ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
    ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
    ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
    ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
    ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
    ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
    ``GL3LLC.LocalWeil.central_finite,
    ``GL3LLC.LocalWeil.central_unramified,
    ``GL3LLC.LocalWeil.epsilon_iso,
    ``GL3LLC.LocalWeil.line_induction]
  let minus_oneInputs := at_infinityInputs ++ substitutionD_coordinateInputs ++ [
    ``GL3LLC.Fourier.Laumon.cycles_equivalence,
    ``GL3LLC.Fourier.Laumon.cycles_monodromy,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak_eq,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.compact,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.vanish,
    ``GL3LLC.Fourier.Stationary.Geometric.descent,
    ``GL3LLC.Full.artin_lines,
    ``GL3LLC.LocalWeil.artinConductor,
    ``GL3LLC.LocalWeil.central,
    ``GL3LLC.LocalWeil.central_unramified,
    ``GL3LLC.LocalWeil.frobenius_degree,
    ``GL3LLC.LocalWeil.last_jump]
  let linear_stalkInputs := minus_oneInputs ++ [
    ``GL3LLC.LocalWeil.recMap_transfer]
  let linear_bridgeInputs := linear_stalkInputs ++ [
    ``GL3LLC.Fourier.PolynomialStalk.Classical.euler,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.gos]
  let trivial_quotientInputs := linear_bridgeInputs ++ [
    ``GL3LLC.Fourier.Invariants.Classical.rank,
    ``GL3LLC.Fourier.Invariants.epsilon_exact]
  let first_inputInputs := second_inputInputs ++ [
    ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
    ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
    ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
    ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
    ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
    ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
    ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
    ``GL3LLC.Fourier.bh_induction,
    ``GL3LLC.LocalWeil.central_finite,
    ``GL3LLC.LocalWeil.central_unramified,
    ``GL3LLC.LocalWeil.epsilon_iso,
    ``GL3LLC.LocalWeil.inclusion_exists,
    ``GL3LLC.LocalWeil.line_induction,
    ``GL3LLC.LocalWeil.projection_surjective]
  let stationary_ratioInputs := minus_oneInputs ++ branchInd_rankInputs
  let uniformizer_changeInputs := linear_bridgeInputs ++ [
    ``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback,
    ``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity,
    ``GL3LLC.ClassicalArtinLocalConstants.rootNumber,
    ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso,
    ``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line,
    ``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer,
    ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
    ``GL3LLC.LocalWeil.central_finite,
    ``GL3LLC.LocalWeil.epsilon_iso,
    ``GL3LLC.LocalWeil.line_induction]
  let firstInputs := first_inputInputs ++ [
    ``GL3LLC.Fourier.Geometry.Classical.finite_image,
    ``GL3LLC.Fourier.Geometry.Classical.katz,
    ``GL3LLC.Fourier.Laumon.cycles,
    ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
    ``GL3LLC.Full.artin_sum,
    ``GL3LLC.LocalWeil.recMap_inclusion]
  let polynomial_fourierInputs := uniformizer_changeInputs ++ [
    ``GL3LLC.Fourier.Invariants.Classical.rank]
  let first_relativeInputs := firstInputs ++ [
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.above_curve]
  let total_compatibilityInputs := polynomial_fourierInputs ++ [
    ``GL3LLC.Fourier.Invariants.epsilon_exact]
  let induction_virtualInputs := total_compatibilityInputs ++ compatibilityInputs ++ [
    ``GL3LLC.Fourier.Stationary.Tower.coordinates,
    ``GL3LLC.Fourier.Stationary.Tower.transitivity]
  let finite_identityInputs := induction_virtualInputs ++ [
    ``GL3LLC.Fourier.Stationary.brauer_zero]
  let determinant_epsilonInputs := finite_identityInputs ++ [
    ``GL3LLC.LocalWeil.central_additive_scale]
  let secondInputs := firstInputs ++ [
    ``GL3LLC.DeligneHenniart.tame_tensor,
    ``GL3LLC.Fourier.Geometry.Classical.compact,
    ``GL3LLC.Fourier.Geometry.Classical.compact_lisse,
    ``GL3LLC.Fourier.Geometry.Classical.regular_origin,
    ``GL3LLC.Fourier.Geometry.Classical.restrict_zero,
    ``GL3LLC.Fourier.Geometry.Classical.stationary,
    ``GL3LLC.Fourier.Laumon.cycles_equivalence,
    ``GL3LLC.Fourier.Laumon.cycles_monodromy,
    ``GL3LLC.Fourier.hasseDavenportLift,
    ``GL3LLC.LocalWeil.open_normal_field,
    ``GL3LLC.LocalWeil.recMap_conjugation,
    ``GL3LLC.LocalWeil.tame_quotient,
    ``GL3LLC.LocalWeil.vector_induction]
  let second_relativeInputs := secondInputs ++ [
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.above_curve]
  let checks := [
    (foundations, [
      ``GL3LLC.Fourier.ActionBlock.det_eq_of_moments,
      ``GL3LLC.Fourier.Stationary.Orbit.invertible,
      ``GL3LLC.Fourier.Stationary.Orbit.frobenius_ratio,
      ``GL3LLC.Fourier.Stationary.Place.value_ratio,
      ``GL3LLC.Fourier.Stationary.trace_constant_dt,
      ``GL3LLC.Fourier.Stationary.Tower.derivative,
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.closed_point,
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.Window.exact,
      ``GL3LLC.Fourier.Geometry.three_power_kernel,
      ``GL3LLC.Fourier.Geometry.reduce_three_power,
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.vanishing]),
    (kernel_cubeInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.kernel_cube]),
    (averageInputs, [
      ``GL3LLC.Fourier.Geometry.Germ.Wild.average,
      ``GL3LLC.Fourier.Geometry.Germ.Wild.reduction]),
    (detectionInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.detection]),
    (reduce_wildInputs, [
      ``GL3LLC.Fourier.Geometry.reduce_wild,
      ``GL3LLC.Fourier.Geometry.wild_character_reduction]),
    (fixed_detInputs, [
      ``GL3LLC.Fourier.Stationary.Residue.fixed_det]),
    (wildAction_traceInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.wildAction_trace]),
    (induced_tower_oneInputs, [
      ``GL3LLC.Fourier.induced_tower_one,
      ``GL3LLC.Fourier.substitutionObject_coordinate]),
    (substitutionD_objectInputs, [
      ``GL3LLC.Fourier.substitutionD_object]),
    (e_pushInputs, [
      ``GL3LLC.Fourier.Stationary.Residue.e_push]),
    (trivialObject_rankInputs, [
      ``GL3LLC.Fourier.trivialObject_rank]),
    (substitutionD_coordinateInputs, [
      ``GL3LLC.Fourier.substitutionD_coordinate,
      ``GL3LLC.Fourier.substitutionD_polynomial_approx]),
    (reduce_swanInputs, [
      ``GL3LLC.Fourier.Geometry.reduce_swan,
      ``GL3LLC.Fourier.Geometry.reduce_preserves_swan,
      ``GL3LLC.Fourier.Geometry.wild_swan_reduction]),
    (at_infinityInputs, [
      ``GL3LLC.Fourier.Stationary.at_infinity]),
    (identity_coordinateInputs, [
      ``GL3LLC.Fourier.Stationary.identity_coordinate]),
    (top_zeroInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.top_zero]),
    (free_and_changeInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.free_and_change]),
    (concentratedInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.concentrated]),
    (phi_pushInputs, [
      ``GL3LLC.Fourier.Stationary.Residue.phi_push]),
    (relativeInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.relative]),
    (second_inputInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.second_input]),
    (compatibilityInputs, [
      ``GL3LLC.Fourier.Stationary.Residue.compatibility]),
    (branchInd_rankInputs, [
      ``GL3LLC.Fourier.branchInd_rank,
      ``GL3LLC.Fourier.Stationary.Place.rank_difference,
      ``GL3LLC.Fourier.Stationary.Place.factor_ratio,
      ``GL3LLC.Fourier.Stationary.product_ratio]),
    (minus_oneInputs, [
      ``GL3LLC.Fourier.Stationary.minus_one]),
    (linear_stalkInputs, [
      ``GL3LLC.Fourier.Stationary.linear_stalk]),
    (linear_bridgeInputs, [
      ``GL3LLC.Fourier.Stationary.linear_bridge,
      ``GL3LLC.Fourier.Stationary.line_identity]),
    (trivial_quotientInputs, [
      ``GL3LLC.Fourier.Stationary.trivial_quotient]),
    (first_inputInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.first_input]),
    (stationary_ratioInputs, [
      ``GL3LLC.Fourier.Stationary.stationary_ratio]),
    (uniformizer_changeInputs, [
      ``GL3LLC.Fourier.Stationary.uniformizer_change]),
    (firstInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.first]),
    (polynomial_fourierInputs, [
      ``GL3LLC.Fourier.Stationary.polynomial_fourier,
      ``GL3LLC.Fourier.Stationary.formal_fourier]),
    (first_relativeInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.first_relative]),
    (total_compatibilityInputs, [
      ``GL3LLC.Fourier.Stationary.total_compatibility]),
    (induction_virtualInputs, [
      ``GL3LLC.Fourier.Stationary.induction_virtual,
      ``GL3LLC.Fourier.Stationary.induction_compatibility,
      ``GL3LLC.Fourier.Stationary.kernel]),
    (finite_identityInputs, [
      ``GL3LLC.Fourier.Stationary.finite_identity,
      ``GL3LLC.Fourier.Stationary.phi_numerical]),
    (determinant_epsilonInputs, [
      ``GL3LLC.Fourier.Stationary.determinant_epsilon,
      ``GL3LLC.Fourier.Stationary.determinant_epsilon_three]),
    (secondInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.second]),
    (second_relativeInputs, [
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.second_relative])]
  for (allowed, decls) in checks do
    for decl in decls do
      for ax in (← Lean.collectAxioms decl) do
        if ax == ``GL3LLC.Fourier.Laumon.cycles_det || !allowed.contains ax then
          throwError "Unexpected axiom {ax} in {decl}"
