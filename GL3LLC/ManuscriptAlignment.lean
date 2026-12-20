import GL3LLC.ManuscriptCorrespondenceProof

/-!
# Additional manuscript proofs and their assumptions

Build with `lake build GL3LLC.ManuscriptAlignment`. This companion is
independent of the project's default entry point. All original terms
and the three earlier Fourier alternatives remain available.

The index refers to references/GL3_local.tex, SHA-256
35d84ec6fa1b0a81f0b923c885feb37089e4b98d45367350f9d1688f665cd5d4.
The theorem numbers occur with the first line of each environment.
The three earlier choices 10.8, 17.1 and 17.4 are in
GL3LLC.ManuscriptFourierProof. The table below covers the other
fourteen and the coefficient extension of 11.5.

* 2.9 uses the equivalent statement in Bushnell–Henniart 1999,
  Lemma 2.5(ii). It derives Henniart's Gaussian convention, then
  makes the normalized absolute-trace formula explicit.
* 5.3 starts with the original simple stratum. 6.1 treats the
  character of the principal subgroup and its extended induction.
* 9.1 uses the connecting map. 9.3 proves the tame induction statement
  via inertia and Mackey. The proof of 11.6 compares both determinant
  values directly. 12.7 uses a cubic extension of constants, so the
  splitting degree divides 39. Its base field is finite as in the paper.
* 11.5 quantifies over comparison isomorphisms for every prime away
  from 3, and proves that these exist. The coefficient assertion is
  for finite local source rings and arbitrary finite algebra changes.
* 14.1 uses a scaled power basis. 14.2 retains the trial in the pure
  case, including its equality obstruction. 15.3 uses the discriminant
  and Frobenius. 15.10 is a remark, with the obstruction to a system
  of permuted lines as its formal conclusion.
* 17.3 includes both the two-character trace-coset statement and the
  application with the trivial character one step deeper. Both use
  fractional ideals in the versions under Checked. 18.1 applies
  homogeneous chains on each orbit and recovers multiplicities by
  four intrinsic ranks, in arbitrary finite dimension.

Every added input has a source or classical statement at its declaration.
The original source registry is checked in the imported ManuscriptAudit.
The extra inputs below comprise the two simple type results, the Witt
connecting map, twelve prime-uniform versions of the geometric and
coefficient inputs, and two classical decomposition facts for 18.1.
The checks do not verify the cited results or the translation of prose.
-/

namespace GL3LLC.ManuscriptAlignment
open Lean Elab.Command

/-- The inherited finite projection input is stated using Cover.presents
and therefore mentions the original raw. Check that no other route to
the old induction assumption remains in the combined proof. -/
private partial def checkInduction (n : Name) : StateT NameSet CoreM Unit := do
  if n == ``GL3LLC.Fourier.Component.Classical.finite_projection then return
  if n == ``GL3LLC.Fourier.bh_induction then
    throwError "Direct dependency on the earlier induction input"
  unless (`GL3LLC).isPrefixOf n || (`_private.GL3LLC).isPrefixOf n do return
  if (← get).contains n then return
  modify (·.insert n)
  let c ← getConstInfo n
  for k in c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
    checkInduction k

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let rows : List (String × Nat × List Name) := [
    ("2.9", 363, [
      ``GL3LLC.ManuscriptLocalProofs.henniart_congruence,
      ``GL3LLC.ManuscriptLocalProofs.gaussian_trace,
      ``GL3LLC.ManuscriptLocalProofs.galois_epsilon_congruence]),
    ("5.3", 631, [
      ``GL3LLC.ManuscriptLocalProofs.minimal_cubic_types,
      ``GL3LLC.Aligned.minimal_cubic_types]),
    ("6.1", 745, [
      ``GL3LLC.ManuscriptLocalProofs.plane_inverse_image,
      ``GL3LLC.ManuscriptLocalProofs.plane_orthogonal,
      ``GL3LLC.ManuscriptLocalProofs.principal_extension,
      ``GL3LLC.ManuscriptLocalProofs.even_type_line]),
    ("8.4", 1168, [
      ``GL3LLC.Aligned.deep]),
    ("9.1", 1235, [
      ``GL3LLC.ManuscriptFourier.polar_decomposition,
      ``GL3LLC.ManuscriptFourier.quadratic_unit,
      ``GL3LLC.Aligned.standard_representative]),
    ("9.3", 1358, [
      ``GL3LLC.ManuscriptFourier.tame_induction,
      ``GL3LLC.ManuscriptAlignment.Checked.Fourier.basic_properties]),
    ("11.5", 1983, [
      ``GL3LLC.Fourier.Geometry.Adic.comparison_exists,
      ``GL3LLC.Fourier.Geometry.Adic.CoefficientStalk.free_and_change,
      ``GL3LLC.ManuscriptAlignment.Checked.Fourier.Geometry.Adic.proposition_11_5]),
    ("11.6", 2066, [
      ``GL3LLC.ManuscriptFourier.determinant_evaluation,
      ``GL3LLC.ManuscriptAlignment.Checked.ManuscriptFourier.specialize_deformation,
      ``GL3LLC.ManuscriptAlignment.Checked.ManuscriptFourier.unified_large_conductor_comparison]),
    ("12.7", 2426, [
      ``GL3LLC.Fourier.TamePower.Manuscript.splitting_degree_dvd,
      ``GL3LLC.Fourier.ManuscriptDescent.tame_descent,
      ``GL3LLC.ManuscriptAlignment.Checked.Fourier.Aligned.equal_characteristic_comparison]),
    ("14.1", 2765, [
      ``GL3LLC.ManuscriptMixed.scaled_discriminant,
      ``GL3LLC.Aligned.ord_derivative]),
    ("14.2", 2775, [
      ``GL3LLC.ManuscriptMixed.pure_companion_obstruction,
      ``GL3LLC.ManuscriptMixed.pure_trial,
      ``GL3LLC.ManuscriptMixed.mixed_depressed]),
    ("15.3", 3313, [
      ``GL3LLC.ManuscriptMixed.Quartic.frobenius_permutation,
      ``GL3LLC.ManuscriptMixed.Quartic.factorization,
      ``GL3LLC.ManuscriptMixed.boundary_quartic_frobenius]),
    ("15.10", 3709, [
      ``GL3LLC.ManuscriptMixed.diagonal_decomposition,
      ``GL3LLC.ManuscriptMixed.no_stable_line,
      ``GL3LLC.ManuscriptMixed.primitive]),
    ("17.3", 3810, [
      ``GL3LLC.IwahoriNormalizer.Manuscript.trace_intersection,
      ``GL3LLC.IwahoriNormalizer.Manuscript.newton_irreducible,
      ``GL3LLC.IwahoriNormalizer.Fractional.fractional_ideals,
      ``GL3LLC.ManuscriptAlignment.Checked.IwahoriNormalizer.Manuscript.regular_common,
      ``GL3LLC.ManuscriptAlignment.Checked.IwahoriNormalizer.Manuscript.regularEquiv,
      ``GL3LLC.ManuscriptAlignment.Checked.IwahoriNormalizer.Manuscript.automorphic_normalized_count]),
    ("18.1", 4000, [
      ``GL3LLC.Full.GeneralBlocks.Homogeneous.twist_free,
      ``GL3LLC.Full.GeneralBlocks.Homogeneous.homogeneous_chains,
      ``GL3LLC.Full.GeneralBlocks.Manuscript.four_ranks,
      ``GL3LLC.Full.GeneralBlocks.Manuscript.unique_isomorphic,
      ``GL3LLC.Full.GeneralBlocks.Manuscript.centered_blocks,
      ``GL3LLC.Full.GeneralBlocks.Manuscript.dimension_formula])]
  let modules := [
    `GL3LLC.ManuscriptLocalProofs,
    `GL3LLC.ManuscriptFourierArguments,
    `GL3LLC.ManuscriptAdicFamilies,
    `GL3LLC.ManuscriptFourierDescent,
    `GL3LLC.ManuscriptMixedProofs,
    `GL3LLC.ManuscriptTraceInduction,
    `GL3LLC.ManuscriptHomogeneousBlocks,
    `GL3LLC.ManuscriptFractionalIdeals,
    `GL3LLC.ManuscriptBlockRanks,
    `GL3LLC.ManuscriptCorrespondenceProof]
  let extra := [
    ``GL3LLC.Fourier.Geometry.Adic.ClassicalInput.compact,
    ``GL3LLC.Fourier.Geometry.Adic.ClassicalInput.compact_lisse,
    ``GL3LLC.Fourier.Geometry.Adic.ClassicalInput.finite_image,
    ``GL3LLC.Fourier.Geometry.Adic.ClassicalInput.regular_origin,
    ``GL3LLC.Fourier.Geometry.Adic.ClassicalInput.stationary,
    ``GL3LLC.Fourier.Geometry.Adic.CoefficientStalk.CompactSupport.Hc,
    ``GL3LLC.Fourier.Geometry.Adic.CoefficientStalk.CompactSupport.above_curve,
    ``GL3LLC.Fourier.Geometry.Adic.CoefficientStalk.CompactSupport.perfect,
    ``GL3LLC.Fourier.Geometry.Adic.CoefficientStalk.CompactSupport.sections,
    ``GL3LLC.Fourier.Geometry.Adic.CoefficientStalk.CompactSupport.support,
    ``GL3LLC.Fourier.Geometry.Adic.CoefficientStalk.CompactSupport.top,
    ``GL3LLC.Fourier.Geometry.Adic.CoefficientStalk.stable_lattice,
    ``GL3LLC.Full.GeneralBlocks.Homogeneous.interval_basis,
    ``GL3LLC.Full.GeneralBlocks.Homogeneous.isotypic_evaluation,
    ``GL3LLC.ManuscriptFourier.Classical.asw_surjective,
    ``GL3LLC.ManuscriptLocalProofs.BK_heisenberg,
    ``GL3LLC.ManuscriptLocalProofs.principal_type]
  let pairs := [
    (``GL3LLC.WittPolar.polar_decomposition, ``GL3LLC.ManuscriptFourier.polar_decomposition),
    (``GL3LLC.WittPolar.quadratic_unit, ``GL3LLC.ManuscriptFourier.quadratic_unit),
    (``GL3LLC.Fourier.tame_induction, ``GL3LLC.ManuscriptFourier.tame_induction),
    (``GL3LLC.Fourier.specialize_deformation, ``GL3LLC.ManuscriptFourier.specialize_deformation),
    (``GL3LLC.Fourier.unified_large_conductor_comparison, ``GL3LLC.ManuscriptFourier.unified_large_conductor_comparison),
    (``GL3LLC.Fourier.laurent_comparison, ``GL3LLC.Fourier.Aligned.laurent_comparison),
    (``GL3LLC.Fourier.equal_characteristic_comparison, ``GL3LLC.Fourier.Aligned.equal_characteristic_comparison),
    (``GL3LLC.Fourier.tame_descent, ``GL3LLC.Fourier.ManuscriptDescent.tame_descent),
    (``GL3LLC.Fourier.comparison_reduction, ``GL3LLC.Fourier.ManuscriptDescent.comparison_reduction),
    (``GL3LLC.CubicParameter.mixed_depressed, ``GL3LLC.ManuscriptMixed.mixed_depressed),
    (``GL3LLC.SelfTwist.invariant_line_of_permuted, ``GL3LLC.ManuscriptMixed.invariant_line_of_permuted),
    (``GL3LLC.BoundaryQuarticFrobenius.factorization, ``GL3LLC.ManuscriptMixed.Quartic.factorization),
    (``GL3LLC.IwahoriNormalizer.regular_mem_K, ``GL3LLC.IwahoriNormalizer.Manuscript.regular_mem_K),
    (``GL3LLC.IwahoriNormalizer.regularEquiv, ``GL3LLC.IwahoriNormalizer.Manuscript.regularEquiv),
    (``GL3LLC.IwahoriNormalizer.regularInduction_iff, ``GL3LLC.IwahoriNormalizer.Manuscript.regularInduction_iff),
    (``GL3LLC.IwahoriNormalizer.regular_dimension, ``GL3LLC.IwahoriNormalizer.Manuscript.regular_dimension),
    (``GL3LLC.IwahoriNormalizer.automorphic_normalized_count, ``GL3LLC.IwahoriNormalizer.Manuscript.automorphic_normalized_count),
    (``GL3LLC.Full.GeneralBlocks.centered_blocks, ``GL3LLC.Full.GeneralBlocks.Manuscript.centered_blocks),
    (``GL3LLC.CubicParameter.minimal_cubic_types, ``GL3LLC.Aligned.minimal_cubic_types),
    (``GL3LLC.CubicComparison.deep, ``GL3LLC.Aligned.deep),
    (``GL3LLC.MinimalCubicDerivative.ord_derivative, ``GL3LLC.Aligned.ord_derivative),
    (``GL3LLC.WittPolar.standard_representative, ``GL3LLC.Aligned.standard_representative),
    (``GL3LLC.IwahoriNormalizer.shift_charpoly_irreducible, ``GL3LLC.IwahoriNormalizer.Fractional.shift_charpoly_irreducible),
    (``GL3LLC.IwahoriNormalizer.Manuscript.common_shift, ``GL3LLC.IwahoriNormalizer.Fractional.common_shift),
    (``GL3LLC.ManuscriptProof.Fourier.laurent_comparison, ``GL3LLC.Fourier.Aligned.laurent_comparison),
    (``GL3LLC.ManuscriptProof.Fourier.equal_characteristic_comparison, ``GL3LLC.Fourier.Aligned.equal_characteristic_comparison),
    (``GL3LLC.Fourier.basic_properties, ``GL3LLC.ManuscriptAlignment.Checked.Fourier.basic_properties),
    (``GL3LLC.ManuscriptFourier.unified_large_conductor_comparison, ``GL3LLC.ManuscriptAlignment.Checked.ManuscriptFourier.unified_large_conductor_comparison),
    (``GL3LLC.Fourier.Geometry.Adic.proposition_11_5, ``GL3LLC.ManuscriptAlignment.Checked.Fourier.Geometry.Adic.proposition_11_5),
    (``GL3LLC.Fourier.Aligned.equal_characteristic_comparison, ``GL3LLC.ManuscriptAlignment.Checked.Fourier.Aligned.equal_characteristic_comparison),
    (``GL3LLC.ManuscriptProof.Full.full_GL3_correspondence, ``GL3LLC.ManuscriptAlignment.Checked.ManuscriptProof.Full.full_GL3_correspondence),
    (``GL3LLC.ManuscriptProof.Full.LL_nonsupercuspidal, ``GL3LLC.ManuscriptAlignment.Checked.ManuscriptProof.Full.LL_nonsupercuspidal),
    (``GL3LLC.ManuscriptProof.supercuspidal, ``GL3LLC.ManuscriptAlignment.Checked.ManuscriptProof.supercuspidal),
    (``GL3LLC.ManuscriptFourier.specialize_deformation, ``GL3LLC.ManuscriptAlignment.Checked.ManuscriptFourier.specialize_deformation),
    (``GL3LLC.Fourier.input_properties, ``GL3LLC.ManuscriptAlignment.Checked.Fourier.input_properties),
    (``GL3LLC.ManuscriptProof.Fourier.prime_swan, ``GL3LLC.ManuscriptAlignment.Checked.ManuscriptProof.Fourier.prime_swan),
    (``GL3LLC.IwahoriNormalizer.Manuscript.regularEquiv, ``GL3LLC.ManuscriptAlignment.Checked.IwahoriNormalizer.Manuscript.regularEquiv),
    (``GL3LLC.IwahoriNormalizer.Manuscript.automorphic_normalized_count, ``GL3LLC.ManuscriptAlignment.Checked.IwahoriNormalizer.Manuscript.automorphic_normalized_count),
    (``GL3LLC.IwahoriNormalizer.Manuscript.regular_common, ``GL3LLC.ManuscriptAlignment.Checked.IwahoriNormalizer.Manuscript.regular_common)]
  let env ← getEnv
  let mut baseline : NameSet := {}
  let mut permitted : NameSet := {}
  for n in [``propext, ``Classical.choice, ``Quot.sound] do
    permitted := permitted.insert n
  for n in extra do
    unless (← getConstInfo n).isAxiom && !permitted.contains n do
      throwError "Invalid extra input {n}"
    permitted := permitted.insert n
  -- ManuscriptAudit already checks all original axioms against the
  -- cited input registry. Reject any further declaration on this side.
  for (mod,data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`GL3LLC).isPrefixOf mod do continue
    for c in data.constants do
      unless c.isAxiom && !c.name.isInternal do continue
      if modules.contains mod then
        unless extra.contains c.name do throwError "Unlisted new input {c.name}"
      else
        baseline := baseline.insert c.name
        permitted := permitted.insert c.name
  unless baseline.size == 184 && extra.length == 17 do throwError "Review input ledger"
  let mut verified : NameSet := {}
  for (num,line,names) in rows do
    if line == 0 || names.isEmpty then throwError "Missing entry at {num}"
    for n in names do
      let c ← getConstInfo n
      unless c.isTheorem || c.isDefinition do throwError "Expected a result at {num}"
      verified := verified.insert n
  for (a,b) in pairs do
    let u ← getConstInfo a
    let v ← getConstInfo b
    unless (← Meta.isDefEq u.type v.type) do throwError "Statement changed at {b}"
    verified := verified.insert b
  for (mod,data) in env.header.moduleNames.zip env.header.moduleData do
    unless modules.contains mod do continue
    for c in data.constants do
      if c.isTheorem || (c.isDefinition && !c.name.isInternal) then
        verified := verified.insert c.name
  for n in verified do
    for ax in ← collectAxioms n do
      if ax == ``sorryAx || !permitted.contains ax then
        throwError "Unexpected dependency {ax} at {n}"
  let final := ``GL3LLC.ManuscriptAlignment.Checked.ManuscriptProof.Full.full_GL3_correspondence
  let general := ``GL3LLC.ManuscriptAlignment.Checked.Fourier.Geometry.Adic.proposition_11_5
  let large := ``GL3LLC.ManuscriptAlignment.Checked.ManuscriptFourier.unified_large_conductor_comparison
  let blocks := ``GL3LLC.Full.GeneralBlocks.Manuscript.centered_blocks
  let tame := ``GL3LLC.ManuscriptFourier.tame_induction
  for n in [final,general,large,blocks,tame] do
    for ax in ← collectAxioms n do
      if ax == ``GL3LLC.Fourier.Laumon.cycles_det ||
          ax == ``GL3LLC.Full.GeneralBlocks.uncentered_blocks ||
          (`GL3LLC.CloseFields).isPrefixOf ax ||
          (n != final && ax == ``GL3LLC.Fourier.bh_induction) ||
          (n == general && ax == ``GL3LLC.Fourier.Geometry.Classical.coeff) then
        throwError "Alternate proof picked up {ax} at {n}"
  for n in [final,``GL3LLC.ManuscriptAlignment.Checked.Fourier.Aligned.equal_characteristic_comparison] do
    let _ ← liftM ((checkInduction n).run {})
  unless rows.length == 15 do throwError "Review manuscript index"
  logInfo m!"Checked {rows.length} manuscript entries, {pairs.length} pairs of statements, {verified.size} declarations and {extra.length} additional external inputs"

end GL3LLC.ManuscriptAlignment
