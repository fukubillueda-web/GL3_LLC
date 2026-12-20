/-!
# Exact source ledger for isolated external inputs

This module is documentation compiled by Lean; it introduces no theorem,
axiom, representation category, or comparison principle.  Each entry records
the exact declaration-level interface used by the production assembly and the
manuscript location that supplies its mathematical content.  The distinction
is deliberate:

* the algebraic, valuation-theoretic, finite, and integer arguments in the
  production modules are Lean proofs;
* the external inputs are cited results or established classical facts.
  Additional sources document the exact formulations used here, including
  cases where the manuscript gives a different proof.

The manuscript source is the checked snapshot
`references/GL3_local.tex` (see `MANUSCRIPT_VERSION.md`).  Line numbers are
included as navigation aids; the stable identifiers are the labelled theorem
or equation names.
-/

namespace GL3LLC.CitedInputSources

structure SourceCitation where
  leanDeclaration : String
  manuscriptLocation : String
  literatureLocation : String
  role : String

def froehlichQueyrut : SourceCitation :=
  { leanDeclaration :=
      "ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero; QuadraticCubicCharacterDelta.deltaFinite_eq_one_of_cube_eq_one"
    manuscriptLocation :=
      "references/GL3_local.tex: proof of Lemma lem:sep-induction-constant (around lines 341-364)"
    literatureLocation :=
      "Prasad, On an extension of a theorem of Tunnell, Compositio Mathematica 94 (1994), Section 2, Theorem 2.2, pp.21-22; the complete formula is also Prasad--Ramakrishnan, Symplectic root numbers of two-dimensional Galois representations: an interpretation, Theorem 1.3, p.4. Prasad cites Froehlich--Queyrut, Inventiones Mathematicae 20 (1973), Theorem 3; that original article was not independently inspected."
    role :=
      "The sole new axiom is the finite-order classical formula for an actual character trivial on the base of a separable quadratic local extension, the actual trace additive character, a nonzero trace-zero element, and every admissible finite-sum denominator. Lean constructs the trace-zero element, proves its square lies in the base by Cayley--Hamilton, and derives the cubic-order character local constant equals one. CubicInductionConstant uses this calculation for the nontrivial-sign branch of the induction lemma. The cubic discriminant square factor is proved in CubicDiscriminantSquareClass without this axiom." }

def quadraticNormCharacter : SourceCitation :=
  { leanDeclaration :=
      "ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter; CubicDiscriminantGaussianInt.exists_discriminant_gaussian_comparison"
    manuscriptLocation :=
      "references/GL3_local.tex: Lemma lem:cubic-quadratic-constants, discriminant character table and eq:sep-low-gauss-match (around lines 1038-1060)"
    literatureLocation :=
      "Romyar Sharifi, Algebraic Number Theory, Chapter 9, Definition 9.3.2, Proposition 9.3.4(a,b), and Theorem 9.3.8, https://www.math.ucla.edu/~sharifi/notes/algnum-ch09.html; the complete displayed tame-symbol formula was checked."
    role :=
      "The only external input is general quadratic norm-character existence, its actual conic norm criterion, quadratic order, and the tame Hilbert-symbol formula in odd residue characteristic. Lean proves uniqueness and square-factor invariance, computes the actual cubic discriminant square class and actual norm residues, derives both parity rows and exact conductors, and uses the existing FML conductor-zero/one formulas to prove the literal Gaussian comparison with Delta(delta), for every integer valuation S=-ord(y). The natural-index stationary specialization is retained. No cubic induction constant, delta value, or Gaussian comparison is axiomatized. CubicInductionConstant.langlandsConstant_eq_deltaFinite supplies the induction comparison. CubicInductionConstant.exists_langlandsConstant_gaussian then gives the formula with lambda." }

def classicalArtinInduction : SourceCitation :=
  { leanDeclaration :=
      "ClassicalArtinLocalConstants.langlandsFiniteReciprocity, continuous_reciprocity_pullback, rootNumber, rootNumber_iso, rootNumber_sum, rootNumber_line, rootNumber_induction_equal_dim; ClassicalFiniteReciprocity.reciprocityCharacter_conjugation and reciprocity_sign_eq_quadraticNormCharacter"
    manuscriptLocation :=
      "references/GL3_local.tex: Lemma lem:sep-induction-constant"
    literatureLocation :=
      "Langlands, On the Functional Equation of the Artin L-functions, Section 1 pp.1-3 and Theorem A p.vii: rank one (i), direct sums (ii), induction (iii), with the finite-sum definition on p.vi; Serre, L'invariant de Witt de la forme Tr(x^2), Section 1.4 p.653; Sharifi, Algebraic Number Theory, Theorem 9.2.2, Proposition 9.2.7, Definition 9.3.2 and Proposition 9.3.4(b)."
    role :=
      "Named Langlands-compatible finite reciprocity and Artin root numbers on actual finite Galois groups and FDRep objects, with general laws only. The character pullback is defined, not an arbitrary caller-supplied epsilon family. Naturality uses actual field/conjugation maps; discriminant/sign compatibility uses any actual basis of any finite separable extension. Finite, Galois and local-field hypotheses are explicitly bound on the named constants. CubicInductionConstant.langlandsConstant_eq_deltaFinite_det proves the cubic lambda identity using the determinant of the actual induced trivial line over the local normal closure."
  }

def classicalThreePointRepresentations : SourceCitation :=
  { leanDeclaration :=
      "ClassicalThreePointRepresentations.three_point_representation_decomposition; ClassicalInductionTransport.indRep_reindex, ClassicalInductionTransport.ind_trivial_of_stabilizer"
    manuscriptLocation :=
      "references/GL3_local.tex: the two finite-group decompositions in the proof of lem:sep-induction-constant"
    literatureLocation :=
      "Sharifi, Abstract Algebra, Chapter 13, Example 13.3.8, Section 13.6, Proposition 13.6.4, Example 13.6.7 and Corollary 13.6.13; https://www.math.ucla.edu/~sharifi/notes/algebra-ch13.html . The bundled three-point statement and source-isomorphism transport are explicitly identified as standard corollaries of these constructions, not verbatim source theorems."
    role :=
      "Actual finite-group characters, sign kernel and FDRep isomorphisms for any transitive three-point action, including nonfaithful actions. The reindexing lemma changes the source by a group isomorphism. For an injective homomorphism into a finite group acting transitively on a finite set, with image exactly the stabilizer of a specified point, induction of the trivial line is isomorphic to the permutation representation. CubicInductionConstant.embedding_stabilizer proves the required stabilizer identity. No local field, epsilon value or cubic lambda equality occurs in these inputs."
  }

/- Exact stationary and correction-character boundary. -/
def stationaryCorrection : SourceCitation :=
  { leanDeclaration :=
      "StationaryCubicManuscript.exists_cubic_stationary_sum_manuscript and StationaryNormalizedCubicManuscript.exists_normalized_cubic_manuscript_local_constant"
    manuscriptLocation :=
      "references/GL3_local.tex: Lemma lem:cubic-stationary-sum, eq:strict-norm-dual and eq:cubic-stationary-sum (around lines 1061-1083)"
    literatureLocation :=
      "Existing compiled FML theorems lamprechtEven, lamprechtOdd, and quadraticSum_norm; the manuscript cites UedaFML, Lemmas 4.2-4.3 and Theorem 4.5"
    role :=
      "The cubic norm expansion, actual twisted quadratic phase, exact conductor, norm-dual coefficient, both stationary parity sums, tame branch, scalar shift, positive square-root Gaussian normalization and actual D0 leading trace identity are proved. The local constant is composed with the actual canonical kappa. This introduces no new external axiom; only the earlier kappa construction uses the two recorded DVR inputs. The legacy CitedCubicStationaryEpsilonInput remains a conditional scalar helper, not a cited theorem." }

def stationaryCoordinateBridge : SourceCitation :=
  { leanDeclaration :=
      "StrictStationaryLaurentCoordinates.qc_to_Q_finite_duality_class and StrictStationaryCoordinates.field_formal_coordinate_value_of_primitive_evaluations"
    manuscriptLocation :=
      "references/GL3_local.tex: proof of Lemma lem:normalized-cubic-stationary, finite-coordinate paragraphs after eq:strict-norm-dual (around lines 2645-2665)"
    literatureLocation :=
      "references/GL3_local.tex: the Lamprecht finite-duality method is cited to UedaFML, Lemmas 4.2-4.5; the displayed cubic coordinate/residue calculation is part of the manuscript proof"
    role :=
      "the quotient-class and formal residue calculations are Lean theorems; the generic helper retains an explicit trace certificate, now constructed from the proved norm-dual existence theorem in StationaryCanonicalNormalizedCubic" }

def stationaryFieldFormalBridge : SourceCitation :=
  { leanDeclaration :=
      "StationaryFieldFormalBridge.absolute_trace_residue_compatibility, qc_character_evaluation_of_trace_certificate, selected_qc_class_of_trace_certificates, trace_certificates_imply_negative_quadratic_phase, normalized_coordinate_is_unique, formal_absolute_trace_correction_value, StationaryQuadraticCoordinateBridge.selectedQFieldAtRadius_quadratic_phase_coordinate, selectedQuadraticPhaseIntegral_field_identity, and StationaryQuadraticCoordinateWitness.selectedQFieldAtRadius_quadratic_phase_evaluation_of_constructed_coordinate"
    manuscriptLocation :=
      "references/GL3_local.tex: proof of Lemma lem:normalized-cubic-stationary, finite-duality and formal-coordinate paragraphs after eq:strict-norm-dual (around lines 2645-2665)"
    literatureLocation :=
      "UedaFML, Lemmas 4.2-4.5, is cited for the finite stationary/duality method; the field-to-formal evaluation at the selected phase is not supplied by that citation as a theorem in the current API"
    role :=
      "the Worker 30 declarations prove residue-trace compatibility, field character evaluation from an explicit trace certificate, quotient-class transport, negative quadratic phase replacement, normalized-coordinate uniqueness, and the formal absolute-trace correction identity.  The main-owned StationaryQuadraticCoordinateBridge and StationaryQuadraticCoordinateWitness construct the denominator unit, concrete xnu, selected integral representative, and transported truncated-DVR/formal Laurent coordinate, and prove the exact field/formal additive-character equality for the selected Q phase.  This closes the selected-Q finite-DVR/formal residue-evaluation subgap without assuming a final field/formal equality.  The prescribed beta+c composition is now proved by StationaryNormalizedCubicKappa; unrelated strict parameter-change applications remain separate." }

def stationaryFiniteDVRDigits : SourceCitation :=
  { leanDeclaration :=
      "StationaryFieldFormalEvaluation.localAddChar_eval_of_finite_teich_jet, exists_ringPolynomial_congruent_to_integral, exists_scaled_ringPolynomial_congruent, canonicalExtensionJet_eq_of_evaluation, localAddChar_eq_logResidue_of_common_polynomial, localAddChar_eq_logResidue_of_formal_truncation, exists_cform_coordinate, and cform_remainder_invisible_on_stationary_monomial"
    manuscriptLocation :=
      "references/GL3_local.tex: finite-DVR/truncated-coordinate passage in the proof of lem:normalized-cubic-stationary (around lines 2645-2665)"
    literatureLocation :=
      "Serre, Local Fields, Part I, Ch. II, §§4-5, for the Teichmuller/uniformizer expansion; the finite character evaluation and conductor-tail calculation are proved in Lean"
    role :=
      "proves finite Teichmuller-jet evaluation, polynomial representatives modulo a truncated maximal-ideal power, the scaled negative-lattice remainder bound, and the character evaluation attached to the canonical truncation of a formal Laurent phase.  StationaryActualDenominatorCoordinate now constructs the prescribed beta+c congruence, and StationaryActualQuadraticEvaluation uses it for the selected quadratic phase" }

def stationaryQuadraticEvaluationCompletion : SourceCitation :=
  { leanDeclaration :=
      "StationaryQuadraticEvaluationCompletion.localAddChar_eq_logResidue_of_truncated_coordinate, selectedQFieldAtRadius_quadratic_phase_evaluation, and selectedQFieldAtRadius_quadratic_phase_eq_correctionValue"
    manuscriptLocation :=
      "references/GL3_local.tex: finite-DVR/formal-coordinate passage in the proof of Lemma lem:normalized-cubic-stationary (around lines 2645-2665)"
    literatureLocation :=
      "Serre, Local Fields, Part I, Ch. II, §§4-5, for the documented DVR/Teichmuller expansion; the selected-Q congruence itself is not supplied by that citation"
    role :=
      "the Lean theorems prove the field-character evaluation and its correction-value specialization from an explicit transported truncated-DVR congruence.  These generic helper theorems retain that hypothesis; the new actual-denominator and normalized-kappa theorems construct and discharge it, without adding a cited stationary-sum axiom" }

def stationaryPrimitiveTrace : SourceCitation :=
  { leanDeclaration :=
      "StationaryFieldFormalBridge.qc_character_evaluation_of_trace_certificate; trace_character_certificate_of_norm_dual"
    manuscriptLocation :=
      "references/GL3_local.tex: proof of Lemma lem:normalized-cubic-stationary, the norm-duality trace sentence following eq:strict-norm-dual (around lines 2645-2658)"
    literatureLocation :=
      "references/GL3_local.tex: the finite stationary/duality calculation is cited to UedaFML, Lemmas 4.2-4.5"
    role :=
      "The production assembly now uses equality of additive-character values psiF(Tr(q*x))=psiF(c*Norm(x)), exactly equivalent to the manuscript norm-dual equation via trace compatibility. It no longer demands the generally impossible exact field identity Tr(q*x)=c*Norm(x) on a lattice. The prescribed beta+c transport and the actual kappa value are now proved in StationaryNormalizedCubicKappa." }

def stationaryCubicRootAssembly : SourceCitation :=
  { leanDeclaration :=
      "StationaryCubicRootAssembly.exists_shifted_normalized_coordinate_of_dilated_cubes, StationaryCubicRootAssembly.shiftedFiniteJet_cube, StationaryCubicRootAssembly.cube_root_unique_char_three, and StationaryCubicRootAssembly.normalized_coordinate_unique_of_dilated_cubes (with the unshifted construction retained as a special case)"
    manuscriptLocation :=
      "references/GL3_local.tex: proof of Lemma lem:normalized-cubic-stationary, the coefficientwise cube-root choices after the finite Laurent expansion (around lines 2645-2665)"
    literatureLocation :=
      "No external theorem is used for this declaration; it is the Lean formalization of the displayed coefficientwise construction, using the proved finite Laurent cube identity"
    role :=
      "constructs A from the finite base jet and C from the correctly shifted jet of order -d, so C^3 represents c_form(U^3) with initial exponent -3d; it then forms Q=C*A/D and proves uniqueness of the cube roots and of Q.  This corrects the valuation-sensitive formal model; the actual field congruence is supplied by StationaryActualDenominatorCoordinate and the final composition by StationaryNormalizedCubicKappa" }

def correctionCharacter : SourceCitation :=
  { leanDeclaration :=
      "ManuscriptCorrectionCharacter.kappaBeta and CorrectionFieldJets.actualManuscriptFiniteJets_of_cubic"
    manuscriptLocation :=
      "references/GL3_local.tex: Lemma lem:correction-character-properties, eq:strict-additive-jets, eq:finite-character-series, and eq:strict-kappa (around lines 2511-2559)"
    literatureLocation :=
      "references/GL3_local.tex: the simple-character model is cited to BK93, Chapter 3, and Bus14, Section 6; the finite local-character identities are proved in the manuscript and in the named Lean modules"
    role :=
      "the Lean construction supplies the finite jets, Laurent coefficient, multiplicativity, depth, base restriction, and principal value; no epsilon factor or GL3 correspondence is hidden here" }

def correctionJetAssembly : SourceCitation :=
  { leanDeclaration :=
      "CorrectionFieldJets.actualManuscriptFiniteJets_of_cubic, CorrectionFieldJets.actualManuscriptFiniteJets_of_absolute_trace_characters, ResidualCharThree.absoluteTraceAddCharThreeUnits_map_of_ringEquiv, and CorrectionFieldJets.canonicalResidueCharacterCompatibility_of_cubic_totally_ramified"
    manuscriptLocation :=
      "references/GL3_local.tex: eq:sep-residue-data and the additive-jet construction in the proof of Lemma lem:correction-character-properties (around lines 1009 and 2528-2548)"
    literatureLocation :=
      "references/GL3_local.tex: the simple-character/additive-character normalization is cited to BK93, Chapter 3, and Bus14, Section 6"
    role :=
      "the exact finite-jet certificate records residue normalization, the depth-zero derivative evaluation, and base/extension residue-character compatibility; the canonical absolute-trace specialization now packages the proved ZMod-3 ring-equivalence transport directly into the finite-jet conclusion, while local character normalization and nontriviality remain explicit; all subsequent Laurent-series and correction-character consequences are proved in Lean" }

/- Exact strict-normalization and parameter-change boundary. -/
def strictParameterChange : SourceCitation :=
  { leanDeclaration :=
      "StrictKappaParameterChange.CitedStrictParameterChange and StrictNormalizationAssembly.CitedBHParameterChange"
    manuscriptLocation :=
      "references/GL3_local.tex: Lemma lem:strict-kappa-stability (lines 2670-2701) and Lemma lem:strict-normalization (lines 2706-2736)"
    literatureLocation :=
      "references/GL3_local.tex: BH19Car, Sections 6.1-6.2; the deep simple-character formula is cited to Bus14, Section 6.5"
    role :=
      "matched parameter layers, compatible representatives, simple-character transport, and wild-different stability; the Lean assembly proves the discrepancy/induction consequences from these exact fields" }

/- The BH input is recorded separately from the common-Iwahori construction. -/
def strictBHParameterChangeInterface : SourceCitation :=
  { leanDeclaration :=
      "StrictKappaParameterChange.CitedStrictParameterChange; StrictNormalizationAssembly.CitedBHParameterChange.simple_character_transport"
    manuscriptLocation :=
      "references/GL3_local.tex: Section 10.6, Lemma 1 (parameter adjustment, invoked at line 1161); Lemma lem:strict-kappa-stability (lines 2670-2701); Lemma lem:strict-normalization (lines 2706-2736); and the explicit simple-character invocation at lines 2813, 2887, and 3038"
    literatureLocation :=
      "Bushnell--Henniart, Local Langlands correspondence and ramification for Carayol representations, BH19Car, Section 6.1 Proposition (2), p.2005 (same simple-character set under the stated parameter perturbation); Section 6.2 Proposition (wild-different stability); Section 10.6 Lemma 1 (parameter adjustment, proved in Section 7.1); and Bushnell, Bus14, Section 6.5 for the deep simple-character formula"
    role :=
      "The cited hypotheses and conclusions are isolated field-by-field. CitedStrictParameterChange records two F-algebra embeddings into one valued ambient field, betaClose at depth -j, the inequalities 0 < j and w < m-j, equality of the two wild-different values, and uniformizerClose at depth m-j+1. CitedBHParameterChange separately records, for every j in the stated range and every Match j x y, fieldLayer membership, existence of a matching y, and equality of the two simple-character values. It no longer contains the phase/correction transport equation. That equation is exposed only through the separate manuscript-owned `ManuscriptPhaseTransport` structure and is consumed by `assembled_cited_parameter_change`. The interface contains no common Iwahori quotient, quotient realization, finite-jet equality, correction-character equality, adapted inducing character, or strict-normalization conclusion. Those remain explicit manuscript-new obligations." }

def strictIwahoriFiniteJet : SourceCitation :=
  { leanDeclaration :=
      "StrictIwahoriFiniteJetBridge.ReducedCommonIwahoriFiniteQuotient; StrictIwahoriFiniteJetBridge.hcoordinate_of_reduced_common_iwahori; StrictIwahoriFiniteJetBridge.kappaBeta_eq_of_matched_degree_two_of_reduced_common_iwahori (with the older CommonIwahoriFiniteQuotient interface retained for compatibility)"
    manuscriptLocation :=
      "references/GL3_local.tex: strict-kappa-stability and strict-normalization, the common Iwahori finite-quotient congruence paragraphs (around lines 2670-2736)"
    literatureLocation :=
      "No external theorem is used by these Lean declarations. BH19Car, Sections 6.1-6.2, is cited only for the separate parameter-change fields recorded in strictBHParameterChangeInterface; the common quotient and coordinate transport below are manuscript-owned obligations"
    role :=
      "the reduced finite-quotient structure is an explicit manuscript-owned obligation: it exposes only the ambient quotient, the two quotient realizations, their ambient congruence, and one direct compatibility of the two canonical truncated-DVR coordinates.  Lean derives hcoordinate and the kappa equality from these fields.  The former auxiliary left/right coordinate maps and realization equations are therefore redundant; neither the common-Iwahori quotient nor its canonical coordinate transport is being imported from BH19Car or hidden as a cited kappa/common-jet theorem" }

def strictIwahoriFiniteQuotientCompatibility : SourceCitation :=
  { leanDeclaration :=
      "StrictIwahoriFiniteJetBridge.ReducedCommonIwahoriFiniteQuotient.toCommon"
    manuscriptLocation :=
      "references/GL3_local.tex: the common Iwahori finite-quotient congruence paragraphs in the proofs of lem:strict-kappa-stability and lem:strict-normalization (around lines 2670-2736)"
    literatureLocation :=
      "No additional theorem is used: the conversion is an elementary composition of the canonical truncated-DVR ring equivalences with the inverse quotient ring equivalences"
    role :=
      "converts the reduced common-Iwahori presentation into the older full presentation by defining the two coordinate maps and proving their realization and transport fields.  It does not construct the common quotient, prove the BH realization, or add a common-jet hypothesis" }

def strictIwahoriQuotientAlgebra : SourceCitation :=
  { leanDeclaration :=
      "StrictIwahoriQuotientRealization.QuotientKernelPresentation.ofQuotientEquiv; StrictIwahoriQuotientRealization.QuotientKernelPresentation.induced_injective; StrictIwahoriQuotientRealization.QuotientKernelPresentation.quotientEquiv; QuotientKernelPresentation.ofQuotientEquiv_quotientEquiv"
    manuscriptLocation :=
      "references/GL3_local.tex: the common Iwahori finite-quotient congruence paragraphs in the proofs of lem:strict-kappa-stability and lem:strict-normalization (around lines 2670-2736)"
    literatureLocation :=
      "No external theorem is used by these declarations; they are the standard ideal-quotient universal property and bijectivity argument in Lean"
    role :=
      "proves only the algebraic bridge from a surjective ring map with exactly the prescribed kernel to an ideal-quotient ring equivalence.  The BH19Car realization of the two field maps, the common ambient quotient, and equality of the field-specific finite jets remain explicit manuscript-level obligations; this entry does not classify them as cited" }

/- Exact boundary integral-basis and cubic-induction boundary. -/
def boundaryIntegralBasis : SourceCitation :=
  { leanDeclaration :=
      "BoundaryIntegralBasis.scaled_power_shell_generation_mod_three_one, BoundaryIntegralBasis.scaled_power_shell_generation_mod_three_two, BoundaryIntegralBasis.exists_scaled_power_basis_mod_three, exists_scaled_power_basis_of_degree_three_residue_one, classical_scaled_integral_basis_input_of_discriminant_order, classical_scaled_integral_basis_input_of_derivative_order, classical_scaled_integral_basis_input_of_degree_three_residue_one_derivative_order, classical_scaled_integral_basis_input_of_degree_three_residue_one, exists_scaled_power_basis_of_mod_maximal_generation, BoundaryTameDescentCompletion.boundary_additive_root_plane_has_nine_distinct_roots, BoundaryTameDescentCompletion.boundary_additive_polynomial_roots_are_exactly_the_plane, and BoundaryIntegralBasis.ClassicalScaledIntegralBasisInput"
    manuscriptLocation :=
      "references/GL3_local.tex: Lemma lem:minimal-cubic-derivative and eq:minimal-cubic-derivative (lines 2765-2772)"
    literatureLocation :=
      "No external bibliographic theorem is cited at this point of the manuscript; the integral-basis assertion is part of the new proof of lem:minimal-cubic-derivative"
    role :=
      "the valuation, shell-by-shell residue lifting, degree-three/residue-degree-one transport to ramification three, ramification-three depth-three containment, Nakayama assembly, final Fin 3 transport, displayed-discriminant order calculation, and packaging into ClassicalScaledIntegralBasisInput are proved in Lean by BoundaryIntegralBasis; no bibliographic theorem is being used to hide an integral-basis or discriminant obligation" }

def boundaryInduction : SourceCitation :=
  { leanDeclaration :=
      "BoundaryRepresentationAssembly.AdaptedRootLiftInput, CubicInductionFormulas, and BoundaryFactorInput; BoundaryInductionCompletion.swan_of_boundary_induction, determinant_of_discriminant_induction, correction_transport_of_explicit_terms, all_twist_factor_equality_from_correction, and boundary_character_completion; BoundaryTameSplittingCompletion2.actual_boundary_tame_splitting_core and its explicit Henselian root-lift declarations"
    manuscriptLocation :=
      "references/GL3_local.tex: Theorem thm:mixed-boundary (lines 2837-2860), Lemma lem:boundary-field-correction (lines 2865-2875), and the displayed boundary quartic eq:boundary-quartic (around line 2847)"
    literatureLocation :=
      "BH19Char, Sections 2.1-2.4 supports the adapted-character model; Bus14, Section 1.1 supports the general compact-induction criterion; neither citation is stated in the manuscript as the bundled root-lift, corrected-character, Swan, determinant, and all-twist certificate"
    role :=
      "The cited Bus14 Section 1.1 input is used only in the following exact form: for an open compact-mod-centre subgroup J of GL₃(F), a finite-dimensional irreducible inducing representation Λ whose GL₃(F)-intertwining is contained in J, and the stated central-character condition, compact induction c-Ind_J^{GL₃(F)} Λ is irreducible and supercuspidal; the converse use supplies an inducing type for a given supercuspidal.  The Lean record CubicInductionFormulas exposes only the resulting irreducibility, imprimitive, Swan, and determinant conclusions and does not claim the criterion itself.  BH19Char Sections 2.1-2.4 is likewise used only for the adapted simple-character model.  The Lean assembly keeps root lift, corrected inducing character, determinant/Swan data, and all-twist factor identities explicit.  BoundaryInductionCompletion proves the conductor arithmetic, determinant cancellation, correction transport, all-twist equality, and character-completion deduction from those exact formulas.  BoundaryTameSplittingCompletion2 proves the typed quartic/additive/octic Henselian lifting, splitting, separability, and root enumeration from an explicit residue root plane.  Finite unramified-residue-field realization, determinant extension, the compactly induced representation construction, and the remaining representation-theoretic construction remain explicit manuscript-owned obligations." }

def boundaryFieldCorrection : SourceCitation :=
  { leanDeclaration :=
      "BoundaryFieldCorrection.boundary_root_normalization, boundary_actual_correction_principal_value, and boundary_character_cube_compatibility"
    manuscriptLocation :=
      "references/GL3_local.tex: Lemma lem:boundary-field-correction (lines 2865-2875), together with eq:boundary-quartic and eq:boundary-3-6"
    literatureLocation :=
      "references/GL3_local.tex: preservation of the simple character under the adapted parameter change is cited to BH19Car, Section 6.1, Proposition (2), p.2005"
    role :=
      "the polynomial, root, phase, cube-compatibility, and correction-character arithmetic is proved in Lean; only the explicitly named simple-character/compact-induction certificate remains external" }

/- Exact tame-descent boundary. -/
def tameDescent : SourceCitation :=
  { leanDeclaration :=
      "BoundaryTameDescentCompletion.galois_invariance_from_indexed_comparison and assembled_cubic_determinant_is_base_character; BoundaryTameSplittingCompletion2.actual_boundary_tame_splitting_core; ConcreteGL3Interfaces.ConcreteGL3Section17Inputs.localConverse"
    manuscriptLocation :=
      "references/GL3_local.tex: Lemma lem:boundary-tame-splitting (lines 3457-3465), Lemma lem:boundary-norm-pullback (lines 3495-3520), Proposition prop:tame-base-self-twists (lines 3536-3565), and Theorem thm:boundary-tame-descent (lines 3628-3690)"
    literatureLocation :=
      "BH19Car, Section 6.1 and BK93, (3.5.11) and (3.3.2) are cited for local simple-character/intertwining ingredients; Hen83, Proposition 3.2 and Lemma 3.2.1 is cited for local converse; the tame splitting, norm pullback, self-twist frame, Galois comparison, and determinant descent are proved in the manuscript"
    role :=
      "finite-plane and conductor-cancellation steps are proved in Lean, and BoundaryTameSplittingCompletion2 now proves the Henselian polynomial-splitting core once the residue root plane is supplied.  The exact cited local-converse interface is the field `ConcreteGL3Interfaces.ConcreteGL3Section17Inputs.localConverse`, namely: for every Weil object sigma and supercuspidals pi₁, pi₂, matching pi₁ sigma and matching pi₂ sigma imply pi₁ = pi₂.  The remaining finite unramified-residue-field realization, norm pullback, self-twist frame, Galois comparison, determinant descent, and representation-theoretic construction are manuscript-new obligations.  The legacy `TameSplittingInput` and `SelfTwistConverseInput` records are not cited theorem interfaces: their former bare `Prop` fields are deliberately not used by the Lean assembly and do not discharge any obligation." }

def boundaryHensel : SourceCitation :=
  { leanDeclaration :=
      "BoundaryHensel.simple_root_lift_existsUnique_of_henselian_local (assembled from simple_root_lift_of_henselian_local and simple_root_lift_unique_of_local)"
    manuscriptLocation :=
      "references/GL3_local.tex: proof of lem:boundary-tame-splitting, the simple-root Hensel-lift sentence (around lines 3460-3468)"
    literatureLocation :=
      "Serre, Local Fields, GTM 67 (1979), Part I, Ch. II, §4, Proposition 7; the Lean proof delegates the exact existence statement to Mathlib.RingTheory.Henselian.HenselianLocalRing.is_henselian"
    role :=
      "the cited ordinary simple-root existence is combined with the elementarily proved local uniqueness to expose the exact unique-lift interface; the GL3 residue quartic, separability, tame splitting, and adapted-character identification remain explicit manuscript obligations" }

/- Exact Section 17 boundary. -/
def section17 : SourceCitation :=
  { leanDeclaration :=
      "ConcreteGL3Interfaces.ConcreteGL3Section17Inputs; ConcreteSection17Certificates.ConcreteSection17Certificate and its derived prime_swan_matching, weil_prime_swan_matching, automorphic_conductor_lowering, and weil_totality; Section17NormalizedCountCompletion.DeterminantNormalizedRepresentatives.normalized_card, normalized_count_of_fourier_orbit_equivalence, and prime_cubic_weil_orbit_count; ConcreteSection17NormalizedCountWitness.normalized_cardinality and toNormalizedCountData; ConcreteSection17LoweringWitness.automorphic_one_step, weil_one_step, and weil_lowering; ConcreteSection17ReducedCertificateAdapter.concrete_GL3_bijection_of_reduced_certificate; ConcreteSection17PrimeOnlyReducedCertificate.concrete_GL3_bijection_of_prime_only_certificate; ConcreteGL3Section17Instantiation.ConcreteSection17Certificate.toCoreInputs and concrete_GL3_bijection_of_certificate"
    manuscriptLocation :=
      "references/GL3_local.tex: Proposition prop:automorphic-normalized-count (lines 3810-3855), Proposition prop:Weil-normalized-count (lines 3857-3893), Proposition prop:prime-Swan-correspondence (lines 3895-3900), Lemma lem:automorphic-conductor-lowering (lines 3903-3912), Lemma lem:Weil-conductor-lowering (lines 3914-3968), Theorem thm:unramified-cubic-pairing (lines 962-989), and Theorem thm:converse (lines 289-294)"
    literatureLocation :=
      "Directly cited theorem inputs are Hen83, Proposition 3.2 and Lemma 3.2.1 (theorem thm:converse, lines 289-294), and BH05I, Section 2.3 plus Proposition/Theorem and Corollary 3.3 with the following remark on p.698 (theorem thm:unramified-cubic-pairing, lines 958-989). The manuscript separately cites Bus14, Section 1.1 for compact induction (line 3832), Bus14, Section 6.5 for the deep simple-character restriction (lines 3909-3911), BK93, Lemma 6.2.5 for unramified self-twists (line 3989), Koch80Sem, Theorem 2 and p.V.7 with Koch80 for the mixed-characteristic normalized count (line 3866), and Lau87, Theorem 2.4.3 for the equal-characteristic Fourier count (line 3868)."
    role :=
      "The declarations in ConcreteSection17Certificates prove the logical assemblies prime_swan_matching, weil_prime_swan_matching, automorphic_conductor_lowering, and weil_totality from explicit lower-level interfaces. The main-owned toCoreInputs adapter is only a record conversion: it fixes matching to GL3Matching and copies the already-derived conclusions, without adding a local-representation theorem. Those interfaces are not all cited theorems: the normalized finite-carrier/counting and lowering arguments are manuscript-new obligations proved in the displayed propositions and lemmas above, while their named local-representation and local-constant ingredients are the direct literature inputs listed in literatureLocation. The Lean certificate does not hide the manuscript-new proofs or the final bijection: normalized carriers/cardinality, automorphic matching existence, Swan-conductor preservation, one-step lowering with its special-family and conductor-zero endpoint, Weil lowering, and analytic epsilon transport remain explicit fields until instantiated from their corresponding manuscript arguments or exact cited theorems." }

/- The two numerical Weil-count inputs are recorded separately because the
   manuscript invokes them as theorems, whereas the automorphic count in the
   preceding proposition is proved in the manuscript itself. -/
def section17KochNormalizedCount : SourceCitation :=
  { leanDeclaration :=
      "Section17CitedCountInputs.Koch80SemNormalizedCarrier; Koch80SemNormalizedCarrier.card"
    manuscriptLocation :=
      "references/GL3_local.tex: Proposition prop:Weil-normalized-count, mixed-characteristic paragraph (lines 3864-3867)"
    literatureLocation :=
      "Koch80Sem, Theorem 2 and p. V.7, with the detailed numerical proof in Koch80"
    role :=
      "Exact cited input: for a mixed-characteristic nonarchimedean local field F with residue cardinality q and a positive integer m with 3 not dividing m, Koch's normalized Galois set R_3(m) is identified with the finite-image irreducible rank-three Weil representations of Swan conductor m and determinant value one at a chosen uniformizer; its numerical equality with the normalized degree-three division-algebra set, together with the stated prime-to-three Howe--Burnside count, yields cardinality 3*(q-1)^2*q^(m-1). The Lean interface consumes only the resulting finite normalized carrier/orbit presentation. It does not claim Koch's theorem, construct Weil representations, or discharge the manuscript-owned comparison with the automorphic carrier." }

def section17LaumonFourierCount : SourceCitation :=
  { leanDeclaration :=
      "Section17CitedCountInputs.Laumon87FourierOrbitInput; Laumon87FourierOrbitInput.toLocalFourierOrbitEquivalence"
    manuscriptLocation :=
      "references/GL3_local.tex: Proposition prop:Weil-normalized-count, equal-characteristic paragraph (lines 3868-3892)"
    literatureLocation :=
      "Laumon, Lau87, Theorem 2.4.3, combined with the local Fourier equivalence and projection formula stated in the manuscript"
    role :=
      "Historical conditional interface. Fourier.fourierOrbitEquiv and fourier_normalized_count prove the orbit bijection and count on actual representations. See inverseFourier and tameOrbitInduction below for their classical inputs." }


def currentStationaryClosure : SourceCitation :=
  { leanDeclaration :=
      "StationaryNormalizedCubicKappa.exists_normalized_cubic_stationary_phase_eq_actual_kappa; StationaryCanonicalNormalizedCubic.exists_canonical_normalized_cubic_stationary_identity_all_depths; StationaryActualPrincipalFactor.actual_principal_factors_congruent_at_correction_depth; StationaryPurePrincipalCoordinate.exists_low_pure_principal_coordinate and exists_high_pure_principal_coordinate; StationaryZeroCoefficient.zero_coefficient_stationary_identity"
    manuscriptLocation :=
      "references/GL3_local.tex: Lemma lem:normalized-cubic-stationary and eq:strict-residue-goal, lines 2606-2665"
    literatureLocation :=
      "The existing proved norm-dual/finite-duality APIs and the two recorded complete-DVR/Teichmuller facts; no new external theorem or axiom"
    role :=
      "The actual stationary correction identity is proved in mixed characteristic: q_c is constructed with norm-duality, and psiE(-q_c^2/(2*(beta+c))) equals kappaBeta on the actual principal factor. The same norm uniformizer and finite polynomial determine C and both field/formal calculations. All canonical A/D/Q data, orders, precision bounds, denominator and principal-unit coordinates, and character evaluations are constructed. Both j<=d and j>d are covered, with q_c=0 above depth; c=0 is supplied separately. Primitive hypotheses retain actual cubic/residue degree, derivative order w+2, strict numerical range, additive conductors/trace compatibility, residue compatibility, and manuscript base-character normalization. This closes the displayed stationary identity, not the remaining epsilon-factor/representation-theoretic applications or the whole GL3 correspondence." }

def currentStrictIwahoriClosure : SourceCitation :=
  { leanDeclaration :=
      "StrictCompatibleUniformizerDepth.coefficient_order_bounds; StrictCompatibleUniformizerDepth.compatibleUniformizerPolynomialOfValuation; StrictIwahoriValuationCompletion.corrected_uniformizer_change_mem_of_valuation"
    manuscriptLocation :=
      "references/GL3_local.tex: Lemma lem:strict-kappa-stability and Lemma lem:strict-normalization, around lines 2670-2736"
    literatureLocation :=
      "BH19Car, Sections 6.1-6.2 for the standard common-order parameter/simple-character transport"
    role :=
      "AUTHORITATIVE CURRENT STATUS: the manuscript-new coefficient-depth deduction from 3 not dividing m and the corrected-uniformizer membership are Lean-proved. The residual boundary is the standard common-order realization/filtration compatibility and the cited BH parameter/simple-character transport, not a hidden coefficient-depth or kappa-equality hypothesis." }


def currentSection17ReducedClosure : SourceCitation :=
  { leanDeclaration :=
      "Section17NormalizedCountAdapter.ConcreteSection17MatchingWitness.matching_swan_preserved; ConcreteSection17MatchingWitness.left_exists; ConcreteSection17NormalizedCountWitness.normalized_cardinality; ConcreteSection17NormalizedCountWitness.toNormalizedCountData; Section17ReducedCertificateAdapter.ConcreteSection17LoweringWitness.automorphic_one_step; ConcreteSection17LoweringWitness.weil_lowering; ConcreteSection17ReducedCertificate.toCertificate; ConcreteSection17ReducedCertificate.concrete_GL3_bijection_of_reduced_certificate; ConcreteSection17Certificates.ConcreteSection17EpsilonTransport; ConcreteGL3Interfaces.ConcreteGL3Section17Inputs.localConverse"
    manuscriptLocation :=
      "references/GL3_local.tex: Section 17 normalized counting, conductor lowering, and final bijection assembly"
    literatureLocation :=
      "Cited inputs are: BH19Char, Section 2.4 Proposition and Bus14, Section 1.1 for the compact-induction/adapted-model presentation; BH05I, Corollary 3.3 and the following remark, p.698 for the unramified-cubic rectifier/pairing; Langlands, Theorem A(iii), p.vii, and Theorem 2.1/Lemma 2.2, pp.7-9, together with GJ72 and UedaFML/UedaSML, Theorem 1.1, for standard epsilon-factor induction and twist transport; and Hen83, Proposition 3.2 and Lemma 3.2.1 for rank-three local converse.  The remaining normalized-carrier/counting, Swan-recovery, lowering, Weil-lowering, and comparison arguments are the manuscript's own displayed propositions/lemmas (references/GL3_local.tex, Section 17 and Theorems thm:mixed-boundary/thm:boundary-tame-descent)."
    role :=
      "AUTHORITATIVE CURRENT STATUS: the Section 17 conclusion-shaped fields fixed-Swan existence, pairwise Swan preservation, normalized cardinality equality, automorphic one-step lowering, final Weil lowering, and the final bijection are all derived in Lean. The cited local-representation and standard epsilon-factor inputs are isolated by exact declaration fields and source references above; they are not counted as unproved manuscript arguments. The manuscript-new parameter construction, objectwise epsilon-exponent/Swan recovery, finite carrier/counting, one-step lowering, Weil lowering, and tame-descent comparison remain explicit obligations in the Lean interfaces until their displayed manuscript proofs are formalized." }

def section17SwanRecovery : SourceCitation :=
  { leanDeclaration :=
      "Section17SwanRecovery.EpsilonExponentSwanInput; swan_eq_of_epsilon_exponent; ConcreteSection17NormalizedCountCoreData.toNormalizedCountData"
    manuscriptLocation :=
      "references/GL3_local.tex: eq:epsilon-exponent (lines 182-188) and Proposition prop:prime-Swan-correspondence (lines 3895-3900)"
    literatureLocation :=
      "The epsilon-factor exponent normalization is stated in references/GL3_local.tex using Langlands Theorem A, p.vii; the displayed Lean theorem is the elementary injectivity bridge from equal exponent observables to equal Swan conductors, not a cited GL3 representation theorem"
    role :=
      "derives Swan-conductor preservation from an explicit injective exponent code and matching observable equality; finite carrier existence, parameter construction, and epsilon-exponent formula remain explicit inputs" }

def section17FiniteCarrierCounting : SourceCitation :=
  { leanDeclaration :=
      "Section17FiniteCarrierCounting.ConcreteSection17FiniteCarrierData.normalized_cardinality; ConcreteSection17FiniteCarrierData.toNormalizedCountCoreData"
    manuscriptLocation :=
      "references/GL3_local.tex: Propositions prop:automorphic-normalized-count and prop:Weil-normalized-count (lines 3810-3893)"
    literatureLocation :=
      "No external theorem is used by these declarations; `Fintype.card_congr` is the standard finite-type cardinality theorem"
    role :=
      "derives the normalized cardinality equality from an explicit equivalence of the two fixed-Swan carriers and packages it into the existing Section 17 core certificate.  The carrier equivalence, its construction, and all parameter/counting representation input remain explicit fields" }

def section17AutomorphicCountArithmetic : SourceCitation :=
  { leanDeclaration :=
      "GL3LLC.automorphic_normalized_card_of_regular_block_sum; GL3LLC.automorphic_normalized_card_of_isotypic_count"
    manuscriptLocation :=
      "references/GL3_local.tex: Proposition prop:automorphic-normalized-count, the final regular-isotypic dimension calculation (lines 3841-3855)"
    literatureLocation :=
      "No external theorem is used by these declarations; they are the natural-number cancellation and power arithmetic following the displayed finite-group block-sum identity"
    role :=
      "The first theorem derives c=3*(q-1)^2*q^(m-1) from the already explicit sum-of-squares identity for regular blocks.  The second also derives the quotient |Kbar_m|/|Hbar| from the displayed group orders.  Neither theorem constructs Kbar_m, Hbar, regular characters, compact induction, irreducible blocks, their common dimension, or the isotypic identity; all of those manuscript-new representation-theoretic inputs remain visible and are not replaced by an arithmetic wrapper." }

def section17CharacterExtension : SourceCitation :=
  { leanDeclaration :=
      "Section17LoweringUnitLayer.exists_lowering_character; Section17LoweringDeterminantCharacter.exists_lowering_character_for_integral_matrices; canonical_unit_layer_extension; one_step_conductor_lowering_of_unit_layer"
    manuscriptLocation :=
      "references/GL3_local.tex: proof of lem:automorphic-conductor-lowering, the finite unit-character extension step (lines 3903-3912)"
    literatureLocation :=
      "No project-defined external axiom is used. The finite-layer extension uses Mathlib divisibility/injectivity of complex units and the proved valuation-zero decomposition; determinant coefficients and valuations are proved in Section17DeterminantDepth."
    role :=
      "The actual character of U_F^a/U_F^(a+1) is constructed as psi(b*(u-1)), with nontriviality and exact conductor a+1 proved from additive conductor -1 and ord(b)=-a. The character is extended continuously to F units. The actual 3 by 3 matrix expansion and coefficient depth bounds are proved, and the determinant character identity follows for pi^a times every integral matrix. Section17IwahoriTrace proves the beta-to-scalar phase approximation from actual radical membership, and exists_lowering_character_for_iwahori proves cancellation of the original parameter phase. Section17IwahoriFixedVector constructs the actual inverse determinant twist of a Mathlib GL3 representation and its nonzero fixed vector from an occurring parameter eigenvector. Section17ScalarApproximation now constructs the exact scalar approximation from a totally ramified cubic parameter and a compatible field embedding. Section17IwahoriFixedGroup proves fixedness for the entire actual group U^(3a), and Section17Supercuspidal proves preservation of actual smoothness, irreducibility and cuspidality. Section17ActualConductorLowering applies the explicitly cited classical depth theory to prove strict Swan decrease. Section17AutomorphicLoweringActual now proves existence of a positive prime-to-three-Swan twist for every actual supercuspidal with actual unramified self-twist number different from three. Its classical type witnesses are supplied by exists_simple_type_data; the ramification deduction, synchronized conjugation, self-twist invariance, and minimum-conductor contradiction are proved. The compact-induction exceptional family and the bridge into the older invariant-record final-correspondence interface remain separate constructions." }

def section17ConcreteCountAdapter : SourceCitation :=
  { leanDeclaration :=
      "Section17ConcreteCountAdapter.ConcreteSection17NormalizedCountWitness.toConcretePrimeSwanCountingFamily; ConcreteSection17NormalizedCountProofData.toCore; ConcreteSection17NormalizedCountProofData.concrete_GL3_bijection"
    manuscriptLocation :=
      "references/GL3_local.tex: Proposition prop:automorphic-normalized-count, Proposition prop:Weil-normalized-count, and Proposition prop:prime-Swan-correspondence (lines 3810-3900)"
    literatureLocation :=
      "Hen83, Proposition 3.2 and Lemma 3.2.1, cited by Theorem thm:converse (lines 289-294), for the fixed-Weil uniqueness premise; the finite-cardinality step is the Lean theorem `Fintype.card_congr`"
    role :=
      "record conversion only: it combines the already explicit normalized orbit equivalence, finite carriers, left existence, and epsilon-exponent Swan recovery with the exact local-converse, one-step lowering, Weil-lowering, and epsilon-transport hypotheses.  It proves no representation-theoretic existence or counting theorem and introduces no new GL3 conclusion; those inputs remain visible in `ConcreteSection17NormalizedCountProofData` and `ConcreteSection17NormalizedCountWitness`" }

def boundaryResiduePlaneConstruction : SourceCitation :=
  { leanDeclaration :=
      "BoundaryResidueRootPlane.boundaryRootModule_card; boundaryRootModule_finrank; boundaryResidueSplittingPlane; boundary_octic_splits_of_residue_splits"
    manuscriptLocation :=
      "references/GL3_local.tex: lem:boundary-tame-splitting, the separable additive residue equation and Hensel lifting around lines 3470-3475"
    literatureLocation :=
      "No project-defined external axiom: Mathlib splitting fields, polynomial root counts, finite-dimensional vector spaces, and the existing Henselian lifting proof"
    role :=
      "Constructs the actual nine-element, two-dimensional F3 root kernel and its basis over the finite residue splitting field. This supplies the former root-plane input to the Hensel proof and yields octic splitting and separability. Realization by a local-field extension, scaling/graded Galois transport (including g(scale)/scale), and degree-four classification remain separate obligations." }

/- The only project-defined external DVR inputs. -/
def trustedDVR : SourceCitation :=
  { leanDeclaration :=
      "GL3LLC.teichmuller_add_error_mem_lattice_three and GL3LLC.truncated_teichmuller_uniformizer_equiv_three"
    manuscriptLocation :=
      "references/GL3_local.tex: eq:strict-additive-jets and the truncated-coordinate passage in the proof of lem:correction-character-properties (lines 2517-2559)"
    literatureLocation :=
      "Serre [Ser79], Local Fields, GTM 67 (1979), Part I, Ch. II, §5, Theorem 4 (unique W(k)-coefficient map and free/Eisenstein structure), Ch. II, §4, Proposition 8 (multiplicative Teichmuller section), and Ch. II, §4, Proposition 5 (convergent uniformizer expansion); truncation at N ≤ e gives the displayed quotient equivalence, while the error estimate is its first p=3 truncation consequence at ord_K(3)=e"
    role :=
      "the two approved complete-DVR facts only; neither axiom contains a correction character, stationary phase, representation, or GL3 comparison conclusion" }

/-- Classical inputs adopted under the user's authorization, with the exact
actual-representation predicates and filtration in the declaration file. -/
def section17ClassicalDepth : SourceCitation :=
  { leanDeclaration :=
      "Section17ClassicalDepth.depth; Section17ClassicalDepth.swanConductor; Section17ClassicalDepth.swan_eq_three_mul_depth; Section17ClassicalDepth.depth_le_of_iwahori_fixed"
    manuscriptLocation :=
      "references/GL3_local.tex: lem:Iwahori-fixed-conductor, first assertion for rank three; lem:automorphic-conductor-lowering, final fixed-vector deduction"
    literatureLocation :=
      "Moy--Prasad, Jacquet functors and unrefined minimal K-types (1996), Theorem 3.5 p.105 and Section 2.1 p.100, with the standard-Iwahori barycenter filtration and standard admissibility of smooth irreducible complex GL3 representations. Bushnell's depth--conductor formula c=n*(1+depth) is checked in Girsch--Kurinczuk, arXiv:2502.00116, Section 3.1 equation (star), p.5, attributed to Bushnell (1987), pp.184--210. No unchecked original theorem number is asserted. URLs and exact hypotheses are recorded in Section17ClassicalDepth.lean."
    role :=
      "Two named standard invariant constants and two classical laws are external axioms. They are indexed by actual Mathlib representations, with concrete congruence smoothness, vanishing unipotent coinvariants and Mathlib irreducibility. The fixed-group condition is actual entrywise Iwahori membership. The Swan bound and all local conductor-lowering deductions are Lean proofs, not axioms. This is a classical-depth proof of the first rank-three bound, not a formalization of the manuscript's analytic GJ proof or its second equality assertion."
  }

/-- The classical classification input is kept distinct from the newly
proved all-representations conductor-lowering conclusion. -/
def section17ClassicalSimpleTypes : SourceCitation :=
  { leanDeclaration :=
      "Section17ClassicalSimpleTypes.exists_simple_type_data; Section17AutomorphicLoweringActual.exists_prime_to_three_swan_twist"
    manuscriptLocation :=
      "references/GL3_local.tex: thm:all-supercuspidals and lem:automorphic-conductor-lowering"
    literatureLocation :=
      "Bushnell, Effective local Langlands correspondence, author draft Section 4.3 pp.11-12, Section 6.3 p.19, Section 6.5 pp.20-21 (Bus14); Bushnell--Henniart, Epipelagic representations, Section 2.1 author p.4 (BH14); Bushnell--Henniart, Asterisque 254 (1999), Section 1.1 p.13, citing BK93 Lemma 6.2.5 for the exact self-twist number. Exact URLs and hypotheses are in Section17ClassicalSimpleTypes.lean."
    role :=
      "One explicitly labelled specialized classical corollary supplies actual field/type data, Sw*e=3*n, t*e=3, level-zero data and raw deep-character occurrence in a conjugate Iwahori order. It supplies neither total ramification, a scalar approximation, a cancelling character, a twisted fixed vector nor a conductor decrease. Those consequences and the minimum argument are Lean proofs. The resulting endpoint has only an actual supercuspidal, fixed ambient additive character/uniformizer, and t!=3 as inputs. In residue characteristic three, BH05I Introduction Section 2 p.685, Proposition 2.1 p.692 and Proposition/Theorem 2.3 pp.694-695 identify t=3 with the regular unramified-cubic family. Corollary 3.3 concerns the rectifier and is not the source of that criterion. The endpoint does not construct the family's inducing pairs or the full correspondence."
  }

def weilReciprocity : SourceCitation :=
  { leanDeclaration :=
      "LocalWeil.recMap, reciprocity, projection_surjective, finite_reciprocity, inclusion_exists, recMap_inclusion, recMap_transfer, recMap_conjugation"
    manuscriptLocation :=
      "references/GL3_local.tex, subsections on Weil representations and conductors, thm:sep-deep, lem:cyclic-equality-character"
    literatureLocation :=
      "Tate, Number theoretic background, §§1.1 and 1.4.1, especially p. 6, https://ncatlab.org/nlab/files/TateNumberTheory.pdf. Birkbeck, On the Langlands Correspondence for Algebraic Tori, §4, pp. 31–32. Sharifi, Algebraic Number Theory, Props. 6.4.8 and 9.2.7, including the third square at https://www.math.ucla.edu/~sharifi/notes/algnum-ch09.html. Langlands, On the Functional Equation of the Artin L-functions, §5 p. 17."
    role :=
      "For any nonarchimedean local field we use geometric reciprocity for W defined on the absolute closure, its smooth character correspondence and its compatibility with finite Galois quotients. For finite separable E/F we use the inclusion with stabilizer image, and the norm and transfer squares. For E/F Galois, conjugating an element in the image of the upper Weil group acts on its inverse reciprocity value by the corresponding field automorphism. The transfer is written in a transitive coset frame with this inclusion. Lean constructs the frame on embeddings, proves smoothness of induction, identifies the determinant and computes twists." }

def weilFactors : SourceCitation :=
  { leanDeclaration :=
      "LocalWeil.artinConductor, central, epsilon_iso, central_finite, line_induction, vector_induction, central_unramified"
    manuscriptLocation :=
      "references/GL3_local.tex, eq:epsilon-exponent, eq:induction, lem:general-inertia, thm:sep-deep"
    literatureLocation :=
      "Langlands, On the Functional Equation of the Artin L-functions, Theorem A (i),(iii), pp. vi–vii and §§1–2, https://publications.ias.edu/sites/default/files/on-the-functional-equation-of-the-artin-l-functions_rpl_6.pdf. Tate, Number theoretic background, §§2.2, 3.4, 3.6, formula (3.6.5), p. 17."
    role :=
      "The two named invariants are used on smooth finite-dimensional complex Weil representations. The laws concern isomorphic smooth representations, inflations from finite Galois extensions, arbitrary lines induced from finite separable extensions and twists trivial on inertia. The same unspecified scalar works for lines and arbitrary smooth finite-dimensional representations induced in coset coordinates. In rank n it occurs to the n-th power. Lean identifies it using the trivial line, recovers the conductor in residue degree one and evaluates all twists for both separable ranges. The unramified twist law uses arithmetic Frobenius and Tate's additive conductor." }

def weilInertia : SourceCitation :=
  { leanDeclaration :=
      "LocalWeil.frobenius_degree, tame_quotient, wild_projection"
    manuscriptLocation :=
      "references/GL3_local.tex, lem:general-inertia and lem:cyclic-equality-high"
    literatureLocation :=
      "Tate, Number theoretic background, §1.4.1, p. 6. Stacks Project, Lemma 58.13.5 (1)–(4), https://stacks.math.columbia.edu/tag/0BUA."
    role :=
      "For a nonarchimedean local field the arithmetic degree has kernel inertia. For each open normal subgroup of inertia containing wild inertia the quotient is cyclic of order prime to the residue characteristic. For each finite Galois quotient the image of wild inertia is a normal p-group. Lean proves triviality of its action on embeddings in prime-to-p degree, finite inertia image, the cyclic restriction criterion, both irreducibility assertions and the finite-image normalization." }

def localConverse : SourceCitation :=
  { leanDeclaration := "GodementJacquet.local_converse"
    manuscriptLocation := "references/GL3_local.tex, thm:converse"
    literatureLocation :=
      "Henniart, La conjecture de Langlands locale pour GL(3), Mémoires SMF 11–12 (1983), §3.2, Lemma 3.2.1 p. 29 and Proposition 3.2, https://www.numdam.org/item/10.24033/msmf.295.pdf. Goldfeld–Jacquet §2.3 p. 8, https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf."
    role :=
      "Two smooth irreducible supercuspidal representations of GL₃ over a nonarchimedean local field have the same scalar action on Fˣ. For a fixed additive character of FML conductor −1 assume equality of their standard epsilon factors at every complex s after every continuous determinant twist. The L-factors in Lemma 3.2.1 are one since all twists remain supercuspidal. The conclusion is existence of an equivariant complex-linear equivalence." }

def godementJacquet : SourceCitation :=
  { leanDeclaration :=
      "GodementJacquet.central, GodementJacquet.functional_equation"
    manuscriptLocation :=
      "references/GL3_local.tex, thm:general-automorphic-factors"
    literatureLocation :=
      "Godement–Jacquet, LNM 260, Thm 3.3, as stated in Jiang–Luo §2.2 (2.7)–(2.9), Thm 2.4(3), pp. 9–10, https://arxiv.org/pdf/2108.03566. Goldfeld–Jacquet §2.2 Thm 2.1 and §2.3 p. 8, https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf. Bushnell–Henniart §1.2 p. 3, https://arxiv.org/pdf/1302.4304."
    role :=
      "For a smooth supercuspidal representation of GL₃ over a nonarchimedean local field and an additive character of FML conductor −1, use the nonzero central epsilon value and the positive trace functional equation with self-dual additive Haar measure. Both L-factors are one. We restrict to Schwartz functions and smooth matrix coefficients with integrable primal and dual integrands each supported on a single determinant shell. Lean constructs the functions, proves these hypotheses, evaluates both integrals and recovers the Swan exponent." }

def strictPerturbation : SourceCitation :=
  { leanDeclaration := "CubicParameter.ClassicalAdjustment.vary"
    manuscriptLocation := "references/GL3_local.tex, lem:strict-normalization and prop:mixed-depressed"
    literatureLocation :=
      "Bushnell–Henniart, Local Langlands correspondence and ramification for Carayol representations, BH19Car §6.1 Proposition (1)–(2) and §6.2 Proposition, published pp. 2005–2006, https://arxiv.org/pdf/1611.09258 p. 64"
    role :=
      "Perturb a minimal totally ramified cubic stratum of prime-to-three level m by an element in radical power −j, j ≤ floor(m/2). The simple-character set is unchanged. For m > 2w the wild different is unchanged. The regular basis changes by the indicated simultaneous conjugation. Choosing the perturbation, normalizing both uniformizers and transporting the characters are Lean proofs." }

def twistConjugacy : SourceCitation :=
  { leanDeclaration :=
      "CubicParameter.ClassicalAdjustment.twist_conjugacy, CubicParameter.ClassicalAdjustment.same_set"
    manuscriptLocation :=
      "references/GL3_local.tex, prop:source-self-twist-bound"
    literatureLocation :=
      "BH19Car §2.3, Remarks (2)–(3), p. 1975, §2.5, Note (2), p. 1977 (preprint pp. 23–25 https://arxiv.org/pdf/1611.09258), quoting BK93 (3.3.2), (3.5.11)"
    role :=
      "For a minimal totally ramified cubic in residue characteristic three, positive m prime to three, additive character of conductor ideal p and a simple character on H¹, use the unrestricted case t=0. Intertwining with a twist of Swan d>0 with 3d<m and an ordinary linearizer of order −d implies conjugacy by an element of the first principal subgroup. Two intertwining simple characters for a single such stratum agree. Lean verifies intertwining on the intersection using compact induction and the self-twist equivalence, and proves the shifted stratum and normalization hypotheses." }

def parameterAdjustment : SourceCitation :=
  { leanDeclaration :=
      "CubicParameter.ClassicalAdjustment.adapted, CubicParameter.ClassicalAdjustment.quadratic"
    manuscriptLocation :=
      "references/GL3_local.tex, adapted simple characters and prop:sep-normal-form"
    literatureLocation :=
      "BH19Char §§1.1, 2.1 Definition and Proposition (2), pp. 5, 11 https://arxiv.org/pdf/1709.09609 and BH19Car §§6.1–6.2 Propositions, (10.1.1), (10.6.1), §10.6 Lemma 1, pp. 64, 97, 105 https://arxiv.org/pdf/1611.09258"
    role :=
      "For a minimal cubic stratum change the parameter of the given simple character, either to an adapted parameter or, in the separable range m > 2w, to one giving the quadratic restriction with unchanged wild different. The chain basis is allowed to change. The occurring representation, inducing character and comparison are handled separately by Lean proofs." }

def minimalCharacters : SourceCitation :=
  { leanDeclaration :=
      "ClassicalIntertwining.compact_induction, minimal_intertwining, type_space"
    manuscriptLocation :=
      "references/GL3_local.tex, prop:minimal-cubic-types and lem:adapted-character-parametrization"
    literatureLocation :=
      "Bus14, Effective local Langlands correspondence, §1.1 Proposition pp. 3–4, §§3.1–3.2 p. 9, §4.1 Lemma and Example p. 10, §4.3 Classification Theorem (2) p. 11, §6.5 pp. 20–21. Author draft at https://maths.dur.ac.uk/events/Meetings/LMS/2011/GRAF11/papers/bushnell.pdf."
    role :=
      "Compact induction of a smooth line on an open subgroup of GL₃ compact modulo the centre is irreducible cuspidal when its intertwining set equals that subgroup. For a minimal generator of a totally ramified cubic extension in the regular basis, with negative order and the two minimality conditions, the simple character is specified by its deep restriction. Its intertwining is contained in the field times the positive layer at ceil(m/2). If it occurs in a supercuspidal, the natural representation of this normalizer on its weight space is irreducible and induces that supercuspidal. Lean proves the minimality and purity conditions and constructs the adapted line, including its dimension argument." }

def fixedSpace : SourceCitation :=
  { leanDeclaration :=
      "ClassicalIntertwining.admissible"
    manuscriptLocation :=
      "references/GL3_local.tex, lem:adapted-character-parametrization"
    literatureLocation :=
      "M. Solleveld, Pseudo-reductive and quasi-reductive groups over non-archimedean local fields, §4.2 Theorem 4.6 p. 42, https://www.math.ru.nl/~solleveld/quasiReductive.pdf."
    role :=
      "Classical admissibility specialized to a supercuspidal complex representation of GL₃. Every compact open subgroup has finite-dimensional fixed space. Lean includes the simple-character space in the fixed space of the (m+1)-st Iwahori layer." }

def deligneHenniart : SourceCitation :=
  { leanDeclaration :=
      "DeligneHenniart.variation_line, congruence_irreducible, permutation_line, tame_tensor, irreducible_line"
    manuscriptLocation :=
      "references/GL3_local.tex, thm:DH and lem:cyclic-equality-high"
    literatureLocation :=
      "P. Deligne and G. Henniart, Sur la variation, par torsion, des constantes locales d’équations fonctionnelles de fonctions L, Invent. Math. 64 (1981), §§0.5–0.7, pp. 92–93, Theorems 4.2(i) and 4.6, Lemmas 4.3 and 4.7, pp. 108–110, https://publications.ias.edu/sites/default/files/Number43.pdf. For finite upper breaks see Sharifi, Algebraic Number Theory, §6.5, Remark 6.5.20(a) and Theorem 6.5.25."
    role :=
      "V is a wild line μ of Swan d in residue characteristic 3, W is χ minus the trivial line with 2 max(0,a(χ)−1) < d. For ψ nontrivial and μ(1+x+x²/2) = ψ(ax) at v(x) > d/2, the central factor of χμ is χ(a)⁻¹ times that of μ. This uses rank-one finite sums and any admissible denominators. Lean constructs a at the appropriate order, verifies the truncation and evaluates χ at a coefficient known only on the smaller subgroup of depth d−Sw(χ). For the congruence use any smooth irreducible Weil representation of break Sw/dim < d against a wild line of Swan d linearized at depth d. The exact permutation formula requires the permutation upper break ≤ b with 2b < d and the truncated coefficient as for variation_line. For a tame permutation tensor with a nonzero smooth representation without wild fixed vectors, the multiplier is its permutation determinant at some Weil element. In irreducible_line use any smooth irreducible V in place of the permutation representation with 2 Sw(V) < d dim V and the truncated coefficient on the line of Swan d. Apply Theorem 4.6 to V minus dim V trivial lines. The s parameter puts the unramified twist on the wild factor." }

def refinement : SourceCitation :=
  { leanDeclaration :=
      "LocalWeil.ClassicalRefinement.exists_class, restrict_class, congruence"
    manuscriptLocation :=
      "references/GL3_local.tex, cor:rsw, lem:coprime-local-descent, prop:cubic-source-congruence and thm:boundary-tame-descent"
    literatureLocation :=
      "Deligne–Henniart (1981) and Henniart (1984) as restated in Bushnell–Henniart, Local tame lifting for GL(n) II, Astérisque 254 (1999), §1.4 p. 16, §§2.1–2.2 pp. 21–22 and Lemma 2.5 p. 27, https://www.numdam.org/issue/AST_1999__254__R3_0.pdf. The proof of Lemma 2.5 attributes (i) to [13], (ii) to [19] and (iii) to the tame consequence of [13]. The restatement is the source checked for the 1984 result."
    role :=
      "Geometric reciprocity, self-dual measure, residue characteristic three, smooth irreducible Weil representation of dimension three irreducible on wild inertia, additive character of conductor the maximal ideal. Part (i) determines a class modulo principal units by the inverse tame twist multipliers for all s. Part (iii) transports a representative by inclusion to a finite separable extension of degree prime to three with the trace character. Part (ii) evaluates the central epsilon factor modulo three-primary roots as a cube root of the inverse determinant at a lift times the cube of the normalized quadratic Gaussian. We restrict to representatives of order minus a natural number, use a uniformizer and Teichmüller lifts in §1.4, and prove the norm, determinant and primary-root calculations in Lean." }

def openNormalField : SourceCitation :=
  { leanDeclaration := "LocalWeil.open_normal_field"
    manuscriptLocation :=
      "references/GL3_local.tex, prop:primitive-rank-one, thm:unramified-cubic-pairing and lem:Weil-conductor-lowering"
    literatureLocation :=
      "Tate, Number theoretic background (1.4.1) and (1.4.5), pp. 6–7, https://www.math.ias.edu/~goresky/pdf/3-01Tate.pdf. Bushnell–Henniart, The local Langlands conjecture for GL(2), §§28.4–28.5, pp. 182–183. For the subgroup correspondence see also Proposition 4.6.2 p. 50, https://pure.manchester.ac.uk/ws/portalfiles/portal/54519422/FULL_TEXT.PDF#page=50."
    role :=
      "For a nonarchimedean local field and a normal finite-index Weil subgroup containing the inertia stabilizer of a finite subset of the algebraic closure, the subgroup is the pointwise stabilizer of an embedded finite Galois extension. Lean proves compatibility with the chosen inclusion, equality of degree and index, and the tame and cubic applications." }

def standardClassFactors : SourceCitation :=
  { leanDeclaration :=
      "GodementJacquet.epsilon_iso, RankThree.AutoClass.standardL, RankThree.AutoClass.standardL_eq_one"
    manuscriptLocation :=
      "references/GL3_local.tex, eq:combined-matching, thm:prime-to-three-supercuspidal, thm:unramified-cubic-pairing"
    literatureLocation :=
      "Godement–Jacquet, Theorem 3.3. See Jiang–Luo §2.2, notation for equivalence classes p. 9 and Theorem 2.4(2)–(3) p. 10, https://arxiv.org/pdf/2108.03566. Goldfeld–Jacquet §2.2 Theorem 2.1 and §2.3 p. 8, https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf."
    role :=
      "For a smooth irreducible cuspidal representation of GL₃ over a nonarchimedean local field, the standard L-function is one. With a fixed character of conductor ideal the maximal ideal, the standard epsilon factor depends only on the isomorphism class. The equality of Swan conductors is proved by exponent recovery." }

def essentiallyTame : SourceCitation :=
  { leanDeclaration :=
      "RankThree.BH.induction_irreducible, induction_parametrization, naive, naive_scalar, correspondence, scalar, twist, epsilon, rectifier"
    manuscriptLocation :=
      "references/GL3_local.tex, prop:admissible-pair-parametrizations, thm:prime-to-three-supercuspidal and thm:unramified-cubic-pairing"
    literatureLocation :=
      "Bushnell–Henniart, The essentially tame local Langlands correspondence I, JAMS 18 (2005), 685–710, https://doi.org/10.1090/S0894-0347-05-00487-X. Text checked at https://paperzz.com/doc/7155076/the-essentially-tame-local-langlands. Introduction §§2–3, pp. 685–686, Appendix A.2 Proposition and A.3 Theorem (A.3.1), pp. 707–709, Proposition and Theorem 2.3 pp. 694–695 and Proposition 2.4(2) p. 695, Theorem 3.1 and Proposition 3.2 pp. 696–697, Corollary 3.3 and remark p. 698. Preservation of the standard local constant is recalled explicitly in Bushnell–Henniart, Langlands parameters for epipelagic representations of GL_n, §2.3 proof of Proposition, p. 7, https://arxiv.org/pdf/1302.4304."
    role :=
      "Degree three, nonarchimedean local field with finite residue field. Essentially tame means p does not divide 3 divided by the number of unramified self-twists. The pair is a separable tamely ramified cubic with a quasi-character not pulled back by norm from F, with factorization on principal units permitted only for an unramified extension. The Appendix gives irreducible essentially tame induction and bijectivity up to field isomorphism. Theorem 3.1 identifies the naïve bijection via the compact induction of §2.3, with scalar action from Proposition 2.4. Proposition 3.2 gives the essentially tame correspondence, central action and twisting. Epsilon preservation is used only untwisted and for the fixed conductor. Corollary 3.3 relates the two maps by an admissible tame correction, with fourth-power bound as stated in the following remark. Its scalar restriction and its triviality on the unramified cubic are Lean deductions." }

def divisionComparison : SourceCitation :=
  { leanDeclaration :=
      "RankThree.division_exists, RankThree.Division.exponent, RankThree.Division.koch, RankThree.Division.jacquet_langlands"
    manuscriptLocation :=
      "references/GL3_local.tex, prop:Weil-normalized-count and prop:prime-Swan-correspondence. Auxiliary comparison of the finite sets before numerical evaluation."
    literatureLocation :=
      "Koch, On the local Langlands conjecture (1979–80), pp. V.3–V.5, cyclic algebra construction, equation (1) and Theorem 2, https://www.numdam.org/item/STNG_1979-1980__8__A5_0.pdf. Henniart, La conjecture de Langlands locale pour GL(3) (1983), §§2.4–2.8 pp. 14–17, §4.2 and Theorem 4.2(b,c) pp. 53–54, §4.5 Theorem p. 56 attributing the numerical result for p = 3 to Koch, and Proposition 5.1(a) p. 77, https://www.numdam.org/item/10.24033/msmf.295.pdf."
    role :=
      "A central division algebra of dimension nine over the local field with its finite-dimensional topology. The exponent is the Godement–Jacquet conductor exponent of a smooth irreducible representation of its multiplicative group of dimension greater than one. For mixed characteristic (0,3) at any fixed nonnegative exponent and nonzero scalar on a chosen uniformizer, Koch in the formulation of Henniart §4.5 gives equal finite counts on the division and irreducible Weil sides. The separate division-algebra bijection of Proposition 5.1(a) preserves the exponent and central character by Theorem 4.2. Lean restricts this bijection to the normalized fibers and converts both exponents at positive Swan. No explicit evaluation of either count is included here." }

def centralScale : SourceCitation :=
  { leanDeclaration := "LocalWeil.central_additive_scale, RankThree.Auto.central_scale"
    manuscriptLocation := "references/GL3_local.tex, eq:epsilon-exponent and final paragraph of thm:supercuspidal-correspondence"
    literatureLocation :=
      "Tate §3.6, as restated in Gan–Gross–Prasad, Astérisque 346, p. 16, https://smf.emath.fr/system/files/filepdf/smf_ast_1-109.pdf. Henniart (1983) §§2.4–2.5 pp. 14–15, https://www.numdam.org/item/10.24033/msmf.295.pdf. Cogdell–Piatetski-Shapiro, Converse theorems for GLn, proof of Lemma 2.1 pp. 161–163, https://www.numdam.org/item/PMIHES_1994__79__157_0.pdf."
    role :=
      "Self-dual measures, geometric reciprocity, nontrivial additive character and nonzero scaling element. On a smooth finite-dimensional Weil representation the central local constant is multiplied by the determinant. For the supercuspidal with given scalar action, the standard epsilon factor is the factor of the pair against the trivial line, so the central multiplier is the central character. The exponent and the equivalence of the two matching conditions are proved in Lean." }

def closeWeil : SourceCitation :=
  { leanDeclaration := "CloseFields.approximation, CloseFields.deligne"
    manuscriptLocation := "references/GL3_local.tex, app:close-fields and lem:close-fields-Weil-transport"
    literatureLocation :=
      "Deligne (1984), §§3.5–3.7, Propositions 3.6.1 and 3.7.1, checked in Ganapathy, The local Langlands correspondence for GSp4 over local function fields, §2 p. 5 before Example 2.2 (approximation), §2.1 pp. 5–6, (2.1)–(2.4) and the paragraph after (2.4), https://arxiv.org/pdf/1305.6088."
    role :=
      "Every local field of characteristic three has arbitrarily close characteristic-zero approximations. For local fields with a pointed truncation of positive length n, Deligne transports irreducible three-dimensional Weil classes of upper break Sw/3 < n preserving the filtration, determinant via reciprocity and Artin factors. The character twists have ordinary conductor at most n and agree on matching units and uniformizers. The two nontrivial additive characters have conductor ideal p and agree on the window p^(1−n)/p. Lean constructs the pointed lift, compatible characters and the restrictions to normalized fibers." }

def closeAuto : SourceCitation :=
  { leanDeclaration := "CloseFields.kazhdan"
    manuscriptLocation := "references/GL3_local.tex, thm:supercuspidal-correspondence, auxiliary argument at arbitrarily high precision"
    literatureLocation :=
      "Ganapathy, https://arxiv.org/pdf/1305.6088, Corollary 3.15, Theorems 4.6(b), 7.3 and 7.6, and the paragraph before Theorem 7.7 on pp. 51–52. For the central character see also Badulescu, Henniart, Lemaire and Sécherre, Lemma 3.11, pp. 20–21, https://lmv.math.cnrs.fr/wp-content/uploads/2024/06/CorpsProches.pdf. Henniart (1983) §2.5, p. 15, https://www.numdam.org/item/10.24033/msmf.295.pdf."
    role :=
      "GL₃ supercuspidals of depth Sw/3 ≤ M with integer M ≥ 1, and GL₁ twists of ordinary conductor ≤ M. Precision 9M + 13 as in Theorem 7.6, matching uniformizers and matching additive characters of conductor ideal p. The Hecke equivalence preserves depth, supercuspidality and scalar action. In ranks (3,1) the gamma factor is the standard epsilon factor of the twist since both L-factors are one. No compatibility of a Langlands correspondence with transfer is used. This input does not supply the sharp precision or the identification of inducing representations in lem:finite-automorphic-transport." }

def weilBlocks : SourceCitation :=
  { leanDeclaration := "Full.block_theorem"
    manuscriptLocation := "references/GL3_local.tex, lem:WD-block-decomposition"
    literatureLocation :=
      "Tate §§4.1.4–4.1.5 and Henniart (1983) §§2.7–2.8 pp. 16–17, https://www.numdam.org/item/10.24033/msmf.295.pdf. The decomposition including uniqueness is restated in Proposition 11.6.2, pp. 103–104, https://math.berkeley.edu/~apaulin/NumberTheoryNotes.pdf."
    role :=
      "Classical classification of Frobenius-semisimple complex Weil–Deligne representations up to simultaneous intertwining, specialized to dimension three. The multiset comprises irreducibles of dimension two and three with zero monodromy and characters tensored by a special block of length m+1. Shifting the name of the base character by an unramified power centers the weights. Decomposes uses actual linear splittings. Lean constructs the blocks and proves the dimension, determinant, twist and factor identities. The finite chain inversion and uniqueness from ranks are proved separately." }

def artinSums : SourceCitation :=
  { leanDeclaration := "Full.artin_sum, Full.artin_lines"
    manuscriptLocation := "references/GL3_local.tex, eq:WD-standard-factors and thm:full-GL3-correspondence"
    literatureLocation :=
      "Langlands, On the Functional Equation of the Artin L-functions, Theorem A (i),(ii) and the definition of the variable s immediately below, p. vii, https://publications.ias.edu/sites/default/files/on-the-functional-equation-of-the-artin-l-functions_rpl_6.pdf. Tate §§3.4–3.6 for the exponent, as in CitedInputSources.weilFactors."
    role :=
      "Smooth complex Weil representations with an intertwining linear identification with a binary sum, or a finite diagonal family of reciprocity characters times arbitrary complex powers of the absolute value. The epsilon factor with self-dual measure multiplies, with the shifted rank-one factors given by Tate's finite sum. These laws contain no assertion about monodromy. The determinant on the quotient and its contribution to the special block are proved in Lean." }

def rankTwoInput : SourceCitation :=
  { leanDeclaration := "RankTwo.AutoClass.standardL, RankTwo.AutoClass.standardEpsilon, RankTwo.bushnell_henniart"
    manuscriptLocation := "references/GL3_local.tex, prop:small-rank-inputs"
    literatureLocation :=
      "Bushnell–Henniart (2006) §42.1, checked via the rank-two statements in Henniart (1983), §2.10 Remark 2 pp. 20–21 and §§3.16–3.18 pp. 45–46, https://www.numdam.org/item/10.24033/msmf.295.pdf. See also Ganapathy Theorem 7.1 (a)–(d), p. 48 and the paragraph before Theorem 7.7, https://arxiv.org/pdf/1305.6088. Godement–Jacquet standard factors as in standardClassFactors."
    role :=
      "Classical supercuspidal correspondence only for rank two over a nonarchimedean local field. It commutes with determinant twists, identifies the central character with the determinant by geometric reciprocity and preserves the standard factors with self-dual measure for all nontrivial additive characters. The two class spaces are quotients of genuine representations. No rank-three correspondence is supplied by this input." }

def langlandsQuotients : SourceCitation :=
  { leanDeclaration := "Full.IrrClass.admissible, Full.classification"
    manuscriptLocation := "references/GL3_local.tex, prop:Langlands-quotients and eq:full-WD-assignment"
    literatureLocation :=
      "Zelevinsky (1980), §1 (admissibility, citing Bernstein–Zelevinsky I, §2.5), §§6 and 9, especially Example 9.2 and Theorem 9.3, https://www.numdam.org/item/ASENS_1980_4_13_2_165_0.pdf. Jacquet (1979), normalized Langlands classification, checked in Badulescu (2008) pp. 6–7, https://arxiv.org/pdf/0704.2920, and Henniart (1983) §§3.17, 3.20–3.24, https://www.numdam.org/item/10.24033/msmf.295.pdf."
    role :=
      "Irreducible smooth complex representations are admissible. In total dimension three, segment data are a multiset of supercuspidals of ranks two and three and character segments of lengths one through three. For each ordering by decreasing unitary exponent, the normalized induction has a unique irreducible quotient, independent of ties. This yields the bijection with all irreducible classes. QuotientOf spells out the parabolics, modulus factors, and quotients by actual surjective intertwiners. The character segments of length two and three are twists of the quotient of flag functions by partial-flag functions. The scalar and twist laws and ordering are proved separately." }

def langlandsFactors : SourceCitation :=
  { leanDeclaration := "Full.IrrClass.standardL, Full.IrrClass.standardEpsilon, Full.jacquet"
    manuscriptLocation := "references/GL3_local.tex, thm:full-GL3-correspondence, local factor calculation"
    literatureLocation :=
      "Jacquet, Principal L-functions of the linear group (1979), §3, Theorem 3.4. See Anandavardhanan–Lu–Matringe–Sécherre–Yang, Theorem 3.1(a,b) p. 12, https://lmv.math.cnrs.fr/wp-content/uploads/2024/03/sign2.pdf, and Henniart (1983) §§2.4–2.6 and 3.20–3.23 pp. 47–49, https://www.numdam.org/item/10.24033/msmf.295.pdf. Jacquet–Langlands, Automorphic forms on GL(2), §2, §3 Theorem 3.3(ii) and Proposition 3.6 pp. 54–56, §13 Theorem 13.1 pp. 215–216, https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/jl-ps.pdf."
    role :=
      "Standard Godement–Jacquet factors with a nontrivial additive character and self-dual measure. On a quotient of the ordered standard module in rank three the factors multiply over its discrete-series blocks. A character segment of length m+1 has the top L-shift m/2. Its epsilon factor multiplies the m+1 Tate shifts and the correction 1 for ramified characters or (−χ(π))^m q^{m(1/2−s)} otherwise. For GL₂ these are the two shifts ±1/2 of Proposition 3.6, and for GL₃ the uncentered character in Henniart §3.20 is χ times the inverse absolute value. The local factors use the simplified rational identities, without pointwise cancellation at poles. This input is entirely automorphic." }

def vectorInduction : SourceCitation :=
  { leanDeclaration := "ClassicalIntertwining.vector_compact_induction"
    manuscriptLocation := "references/GL3_local.tex, prop:automorphic-normalized-count, compact induction"
    literatureLocation :=
      "Bushnell, Effective local Langlands correspondence (Bus14), author draft §1.1 pp. 3–4, Proposition p. 4, https://maths.dur.ac.uk/events/Meetings/LMS/2011/GRAF11/papers/bushnell.pdf."
    role :=
      "For GL₃ over a nonarchimedean local field, an open subgroup compact modulo the center, and a finite-dimensional irreducible complex representation fixed by an open subgroup, equality of the self-intertwining set with the inducing subgroup implies irreducibility and cuspidality of compact induction. The action is by right translation on functions of finite support modulo the subgroup. The reversal of the two intertwining actions replaces the conjugating element by its inverse. The exclusion of other intertwiners, uniqueness, Swan exponent, finite-dimensional inducing space, descent and block count are proved in Lean." }

def wittReciprocity : SourceCitation :=
  { leanDeclaration := "WittPolar.artinSchreierWitt, WittPolar.ghost_residue, WittPolar.explicit_residue"
    manuscriptLocation := "references/GL3_local.tex, subsec:Witt-unit-evaluations, lem:full-Witt-quadratic-depth and lem:character-evaluation-family"
    literatureLocation :=
      "Abbes–Saito (AS10), Local Fourier transform and epsilon factors, Compos. Math. 146 (2010), §2.5, (2.5.1–2), pp. 1512–13, and proof of Proposition 8.11, pp. 1540–42, especially (8.11.3) and the reduction of the trace on the last layer. https://doi.org/10.1112/S0010437X09004631 and https://arxiv.org/pdf/0809.0180 pp. 33–34."
    role :=
      "For a finite field k of characteristic three, a vector of length n+1 over k((u)) has a solution of F(y)−y=a over the algebraic closure. Its character is the negative exponential of the displacement under a geometric reciprocity lift, divided by 3^(n+1), for every solution and every natural representative. For arbitrary integral lifts of the coordinates and of the reciprocity argument with an inverse, explicit_residue gives (8.11.3) on the whole truncated ring. The displacement is minus the sum over all Witt Frobenius conjugates of the ghost logarithmic residue modulo 3^(n+1). For integral Laurent lifts of the coordinates and a unit with inverse over W(k), when the ghost logarithmic residue is 3^n times the residue of Z, the character is the positive trace exponential of the residue of the reduction of Z. The proof verifies this equality integrally before applying the theorem. The filtration, the quadratic evaluation and the existence of standard polar representatives are Lean deductions." }

def tameFourierInduction : SourceCitation :=
  { leanDeclaration := "Fourier.bh_induction"
    manuscriptLocation := "references/GL3_local.tex, lem:Fourier-basic-properties, first assertion"
    literatureLocation :=
      "Bushnell–Henniart, The essentially tame local Langlands correspondence I (2005), Introduction §3 p. 686 and Appendix A.2 Proposition pp. 707–708, https://doi.org/10.1090/S0894-0347-05-00487-X. Text checked at https://paperzz.com/doc/7155076/the-essentially-tame-local-langlands."
    role :=
      "Irreducibility only, for induction from an admissible pair in any finite separable tame extension of nonarchimedean local fields. For every intermediate field K, triviality on the full norm kernel must force [E:K]=1 and triviality on its principal units must force e(E/K)=1. These tests imply the two required norm factorization tests. Fourier.admissible_of_coprime proves both by specific norm calculations. The Swan and inertia assertions are proved separately." }

def localFourier : SourceCitation :=
  { leanDeclaration := "Fourier.Laumon.cycles and Fourier.Laumon.cycles_equivalence"
    manuscriptLocation := "references/GL3_local.tex, eq:Fourier-construction and lem:Fourier-basic-properties"
    literatureLocation :=
      "Laumon, Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil, Publ. Math. IHÉS 65 (1987), §§2.1.2.4–5 p. 152, 2.4.1–2.4.2.3 pp. 162–163 and Théorème 2.4.3 (i),(iii) a–c pp. 163–164. https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf"
    role :=
      "First vanishing cycles with kernel ψ(b/t), finite k of characteristic p, auxiliary ℓ distinct from p, fixed coefficient identification with ℂ, nontrivial prime-field ψ. On smooth irreducible finite-image inputs the slope is Swan/rank. From zero the new rank is rank + Swan. From infinity we require slope > 1 and the rank is Swan − rank. The exact equivalences on the slope ranges identify subobject lattices since these ranges are stable under subobjects. Swan is preserved for the smooth output." }

def localMonodromy : SourceCitation :=
  { leanDeclaration := "Fourier.Laumon.cycles_monodromy"
    manuscriptLocation := "references/GL3_local.tex, lem:Fourier-basic-properties"
    literatureLocation :=
      "Grothendieck’s ℓ-adic monodromy theorem as stated in Benois, An introduction to p-adic Hodge theory, §7.2.1 and Theorem 7.2.3(ii), p. 58. https://www.math.u-bordeaux.fr/~dbenoua/Documents/p-adic-Hodge-final.pdf"
    role :=
      "For the ℓ-adic local Fourier stalk over k((t)), k finite of characteristic p, ℓ ≠ p, smooth finite-image input and nontrivial ψ, an open subgroup of inertia acts by exponentials of multiples of a nilpotent endomorphism and therefore fixes its kernel. We retain only this kernel conclusion. Smoothness of simple outputs is deduced in Lean." }

def stationaryAtInfinity : SourceCitation :=
  { leanDeclaration := "Fourier.abbes_saito"
    manuscriptLocation := "references/GL3_local.tex, prop:cubic-deformation, eq:unified-generic-induction"
    literatureLocation :=
      "Abbes–Saito, Local Fourier transform and epsilon factors, Compos. Math. 146 (2010), §1.11 p. 1511, §§2.13–2.16 p. 1517, §§3.1–3.4 pp. 1518–1519, Theorem 3.9 (iv′), (3.9.1) p. 1521. https://doi.org/10.1112/S0010437X09004631. For (3.3.4) at 1 use Laumon §1.4.3.2 pp. 150–151. For henselizations see Stacks 0BXX Lemma 53.2.4 and 0GIN Lemma 10.156.1. Completion equivalence by Krasner as recalled in Conrad–Masullo, Appendix A.2 p. 50, https://virtualmath1.stanford.edu/~conrad/BSDseminar/Notes/L4.pdf."
    role :=
      "Finite k in characteristic 3, positive-order rational local parameters U,T giving finite generically étale maps, b=1/U, d=1/T. Smooth simple finite-image induction of a finite character of the source trait, slope >1. Its inducing line is tame times an inverse Witt character of length n+1 with n>0 trivialized by a cyclic extension of degree 3^(n+1). The Witt vector is nonzero of filtration ≤m, ord(uD) = −m, D + d b′ = 0, logarithmic derivative orders 0 and 1, 3<m. The output is the pushforward of that line times the Artin–Schreier line of bd, the quadratic line of −d′/(2b′) and the unramified negative quadratic sum. The proof of the hypotheses, the conversion to the discriminant, and removal of both twists are in FourierGeneric and FourierStationaryLine." }

def fourierDeterminant : SourceCitation :=
  { leanDeclaration := "Fourier.Laumon.cycles_rank_zero and Fourier.Laumon.cycles_det"
    manuscriptLocation := "references/GL3_local.tex, eq:unified-two-functionals and thm:unified-cubic-epsilon-bridge"
    literatureLocation :=
      "Laumon (1987), §§2.1.2.4–5 p. 152, Théorème 2.4.3(i)b p. 163, (3.1.5.2) p. 185, §§3.1.5.4–8 pp. 186–187, Théorème 3.5.1.1 p. 196 and 3.6.2(i)a pp. 200–201, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf. For the Weil convention see Abbes–Saito (2010) §§8.2–3, (8.3.5) p. 1537, (9.1.2–3) p. 1542, https://doi.org/10.1112/S0010437X09004631. See Tate (3.6.5) for the s-shift and Gan–Gross–Prasad (2012) §5 p. 16 for the identification of the self-dual central value."
    role :=
      "Apply only to smooth finite-image representations over the Laurent field of a finite field of characteristic p, nontrivial prime-field additive character, fixed auxiliary ℓ different from p and coefficient identification with ℂ. From zero the rank is rank plus Swan, equivalently Artin conductor plus the dimension of inertia invariants. For a lift of the parameter under geometric reciprocity the determinant of minus the action on first vanishing cycles is the modified local constant. For dt the conductor is zero and volume one on the integers is self-dual. The modified constant is the determinant of minus geometric Frobenius on inertia invariants times the ordinary epsilon factor at s=0. Lean proves removal of the finite-image twist, the shift to the central value, the change to dt/t, and the derivative formula for general Laurent substitutions. This uses Laumon’s published determinant theorem in addition to the results cited for the manuscript’s alternative derivation." }

def upperBreak : SourceCitation :=
  { leanDeclaration := "LocalWeil.last_jump"
    manuscriptLocation := "references/GL3_local.tex, lem:single-break"
    literatureLocation :=
      "Deligne and Henniart (1981), Sur la variation, par torsion, des constantes locales, §§0.3–0.6, pp. 91–92, https://publications.ias.edu/sites/default/files/Number43.pdf. For the finite Herbrand formula see Sharifi §6.5, Definitions 6.5.18–19 and Remark 6.5.20(a), https://www.math.ucla.edu/~sharifi/notes/algnum-ch06.html."
    role :=
      "For a smooth irreducible finite-dimensional complex Weil representation of a nonarchimedean local field, the final upper jump b is nonnegative, Swan equals b times dimension, invariants at b vanish if b is positive and all higher groups act trivially. Unramified representations have b = 0. Upper groups are defined by restriction to finite Galois quotients. Lean proves the invariant-space dichotomy, the determinant bound and the twist assertions." }

def gaussLift : SourceCitation :=
  { leanDeclaration := "Fourier.hasseDavenportLift"
    manuscriptLocation := "references/GL3_local.tex, thm:unified-large-conductor-comparison, lines 2093–2107"
    literatureLocation :=
      "Davenport–Hasse lifting theorem as stated in Davenport–Hasse’s Theorem for Polynomial Gauss Sums over Finite Fields, Theorem 1.1, p. 2, equation (1.5) with (1.1)–(1.3), https://arxiv.org/pdf/1610.07817."
    role :=
      "For a finite extension of finite fields and nontrivial complex multiplicative and additive characters on the base, the negative Gauss sum lifts by the degree power under norm and trace. The multiplicative character in (1.5) is the inverse of the input in Langlands normalization. The quadratic specialization, sign, cardinality factor and application to both residual sums are proved in Lean." }

def etalePaths : SourceCitation :=
  { leanDeclaration := "AffineEtale.path_exists"
    manuscriptLocation := "references/GL3_local.tex, lem:unified-affine-detection"
    literatureLocation :=
      "Stacks Project, §58.6, Definition 58.6.1 and Theorem 58.6.2(2), https://stacks.math.columbia.edu/tag/0BQ8."
    role :=
      "For the spectrum of a commutative integral domain and any two geometric points, the fiber functors on finite étale covers are isomorphic. The spectrum is connected. Lean models the functors by lifts into algebraically closed fields and a path by a natural family of equivalences." }

def etaleGeneric : SourceCitation :=
  { leanDeclaration := "AffineEtale.generic_surjective"
    manuscriptLocation := "references/GL3_local.tex, lem:unified-affine-detection"
    literatureLocation :=
      "Stacks Project, proof of Proposition 58.11.3, https://stacks.math.columbia.edu/tag/0BQM, and Lemma 58.6.3, https://stacks.math.columbia.edu/tag/0BQ8."
    role :=
      "For an integrally closed domain the absolute Galois group of its fraction field surjects onto the fundamental group at a geometric generic point. The map acts by postcomposition on geometric fibers. Lean factors this map through the principal open and checks normality for the polynomial ring." }

def openChebotarev : SourceCitation :=
  { leanDeclaration := "AffineEtale.chebotarev"
    manuscriptLocation := "references/GL3_local.tex, lem:unified-affine-detection"
    literatureLocation :=
      "Laumon (1987), proof of Proposition 1.1.2.1, p. 138, arithmetic Chebotarev cited there as [Se 5], Theorem 7, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf."
    role :=
      "For a finite field k and a nonzero polynomial H the closed-point geometric Frobenius conjugacy classes are dense in the arithmetic fundamental group of D(H), a smooth geometrically connected curve. Points are surjective maps to finite fields and Frobenius is inverse arithmetic Frobenius. Lean proves surjectivity onto the whole line, detection there and passage to separating reductions." }

def arbitraryRankGJ : SourceCitation :=
  { leanDeclaration := "GeneralIwahori.conductor, GeneralIwahori.functional_equation"
    manuscriptLocation := "references/GL3_local.tex, lem:Iwahori-fixed-conductor, lines 3770–3798"
    literatureLocation :=
      "Godement–Jacquet, Theorem 3.3, in Jiang–Luo §2.2, (2.7)–(2.9) and Theorem 2.4(1),(3), pp. 9–10, https://arxiv.org/pdf/2108.03566. Goldfeld–Jacquet, §2.2 Theorem 2.1, §2.3 p. 8, https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf. Bushnell–Henniart §1.2 p. 3, https://arxiv.org/pdf/1302.4304."
    role :=
      "For a smooth irreducible complex cuspidal representation of GLₙ over a nonarchimedean local field with n > 1, the standard exponent for ψ of conductor −1 is a(π) − n. Use the existing Swan invariant at n = 3. For a Schwartz function and smooth matrix coefficient with integrable product supported at determinant order zero, the dual integral converges absolutely for small positive z = q^(s−(n+1)/2). Its weight is z to the determinant order, and the factor is a fixed nonzero scalar times z to minus the Swan exponent. Both standard L-factors equal one. Lean proves the test function and coefficient assertions, the support bounds and the conclusions by a limiting estimate on this convergent interval." }

def finiteDuality : SourceCitation :=
  { leanDeclaration := "ClassicalArtinLocalConstants.rootNumber_dual"
    manuscriptLocation := "references/GL3_local.tex, eq:epsilon-duality, lem:odd-closure-induction-constant"
    literatureLocation :=
      "Tate, Number theoretic background, p. 15 (3.4.4), (3.4.7), in the explicit root-number form of Rohrlich, Galois invariance of local root numbers, p. 9 (2.5), https://math.bu.edu/people/rohrlich/invariance.pdf#page=9. For the local inverse formula in arbitrary residue characteristic see Česnavičius, Local factors valued in normal domains, §§3.1, 3.4 (3.4.1) and Corollary 5.11, https://arxiv.org/pdf/1312.3485."
    role :=
      "For a finite Galois extension of a nonarchimedean local field, a complex representation V of its Galois group and a nontrivial additive character with self-dual measure, the product of the central Artin constants for V and its contragredient is the determinant character at −1 by local reciprocity. Lean proves its triviality in odd degree, the Frobenius–Schur argument, pairing of the nontrivial constituents and the applications to the permutation action and the thirteenth power cover." }

def relativeFourier : SourceCitation :=
  { leanDeclaration := "Fourier.Geometry.Classical.coeff, Fourier.Geometry.Classical.compact, Fourier.Geometry.Classical.compact_lisse"
    manuscriptLocation := "references/GL3_local.tex, prop:Fourier-determinant-families, lines 1982–2044"
    literatureLocation :=
      "Laumon, Transformation de Fourier (1987) §§0.5–0.7, 1.2, 2.3, 4.1.1, pp. 139, 161, 203, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf. Deligne–Laumon, Semi-continuité du conducteur de Swan (1981), Theorem 2.1.1 and Corollary 2.1.2, pp. 185–187, https://www.numdam.org/item/AST_1981__82-83__173_0.pdf."
    role :=
      "Fix the comparison with the algebraic closure of ℚ₂. Over a finite field of characteristic three, take the generic stalks of compactly supported degree one on the b-line with kernel ψ(b/t), restricted to t ≠ 0. The input on A¹ × Gm is lisse over a finite coefficient extension up to a constant Weil scalar. On the relative projective line the boundary is two disjoint sections, with extension by zero there. For the tensor with the kernel, constancy of the sum of rank plus Swan at both sections gives a lisse direct image with these stalks by proper base change. The conductor is constructible, so constancy is tested on all finite points. Apply the criterion on integral reductions (wild inertia has pro-three image), restoring the constant scalar by projection. Lean computes the two boundary terms." }

def stationaryGerms : SourceCitation :=
  { leanDeclaration := "Fourier.Geometry.Classical.stationary, Fourier.Geometry.Classical.regular_origin"
    manuscriptLocation := "references/GL3_local.tex, prop:Fourier-determinant-families, eq:unified-second-stationary-phase"
    literatureLocation :=
      "Laumon (1987), §2.3.1.3(ii) p. 159, §2.3.3.1(iii) p. 161, §§2.4.2.2–3 and Theorem 2.4.3(i),(iii) pp. 163–164, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf."
    role :=
      "On a finite-field fibre of the preceding compact transform, the sheaf is lisse away from zero and extended by zero there. At dual infinity the class is the sum of the local transform from zero and the transform of the part with slopes strictly above one at infinity. The rational finite puncture contributes no translation factor. The equality is on traces of all Weil elements, with unramified scalars carried through by projection. If all slopes at infinity exceed one, the dual origin is regular and its class has zero Swan." }

def torusSource : SourceCitation :=
  { leanDeclaration := "Fourier.Geometry.Classical.katz, Fourier.Geometry.Classical.finite_image"
    manuscriptLocation := "references/GL3_local.tex, prop:Fourier-determinant-families, lines 1982–2027"
    literatureLocation :=
      "Gabber–Katz as recalled by Laumon (1987) §2.2.2.2 and following paragraph p. 157, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf. Stacks Project, Tags 03PK, 03QP, 0959 and 03QT (Kummer covering, finite direct image, stalks and locally constant sheaves)."
    role :=
      "Over a finite field of characteristic three a finite-image character at a rational puncture of Gm extends with tame ramification at the opposite end. Only its pullback at the origin of an auxiliary affine parameter is prescribed. For r positive prime to three and c nonzero, direct image of a lisse line by b = c X^r is lisse with the two Laurent actions induced from the line. In reciprocal coordinates the coefficient is inverted. Constant Weil scalars pass through projection. Lean constructs the constant family, incorporates arbitrary unramified twists and the varying Witt line, identifies induction in the fixed coordinates and proves the tame decomposition." }

def relativeRestriction : SourceCitation :=
  { leanDeclaration := "Fourier.Geometry.Classical.restrict_zero"
    manuscriptLocation := "references/GL3_local.tex, prop:Fourier-determinant-families, lines 1997–2044"
    literatureLocation :=
      "D. Takeuchi, On continuity of local epsilon factors of ℓ-adic sheaves, IMRN 2023, no. 17, 14610–14666, Definition 3.3 and Proposition 3.4(1)–(4), pp. 14641–14642. Laumon (1987), §§2.4.2–3, pp. 163–164, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf."
    role :=
      "Extend the finite field of constants of a Laurent trait in characteristic three, using the same prime-field additive character. Local Fourier from zero commutes with this base change and is exact on sheaves. The assertion is on characters of the Weil groups, so the hypothesis and conclusion compare traces on every element after restriction. Use finite coefficient reductions in a stable lattice and projection for unramified lines. Lean identifies the restriction on the fixed packet from the actual global action and checks the two twists and determinants." }

def boundaryInertia : SourceCitation :=
  { leanDeclaration := "Fourier.Geometry.Classical.generic_inertia"
    manuscriptLocation := "references/GL3_local.tex, lem:tame-symbol-line, lines 1882–1891"
    literatureLocation :=
      "Deligne, SGA 4½, Théorèmes de finitude, 1.1 and 1.9. See also Formality in the Deligne–Langlands Correspondence, IMRN 2024, Theorem 5.2, p. 6065, doi:10.1093/imrn/rnad297. For inertia on the strict trait see Stacks 0BTD."
    role :=
      "For the open immersion of the relative torus into the affine plane over the finite field, apply constructibility and generic base change of the ordinary direct image to the regular permutation module over 𝔽₂ on the finite character image. On some principal dense open of the parameter line the boundary stalk dimension is constant and equals that on each vertical trait. This dimension counts inertia orbits and equals the size of the image exactly for trivial inertia. Thus the test is equivalent there to the one on the completed strict generic trait. Lean finds a point of that open and applies the test to the Kummer pullback." }

def boundaryPurity : SourceCitation :=
  { leanDeclaration := "Fourier.Geometry.Classical.purity, Fourier.Geometry.Classical.trait"
    manuscriptLocation := "references/GL3_local.tex, lem:tame-symbol-line, lines 1882–1891"
    literatureLocation :=
      "Zariski–Nagata purity, Stacks Lemma 58.21.4 (0BMB), SGA 1 X Theorem 3.1. Stacks 0BTD and Lemma 10.153.7 (04GK), finite étale equivalence for henselian rings."
    role :=
      "The normalization of the regular affine plane in a finite étale cover of the relative torus is étale if the generic boundary inertia is trivial, since the zero section is the only missing divisor. This gives extension of the finite character. On the complete vertical trait a finite character from the plane factors through the residue action. At order one its value is geometric Frobenius on the section. Lean proves the uniform degree bound, kills inertia on the signed cover and computes the norm, the resulting values and the scalar restoration at each precision." }

def affineComponents : SourceCitation :=
  { leanDeclaration := "Fourier.Component.Classical.affineLine, Fourier.Component.Classical.affine_zero, Fourier.Component.Classical.affine_top, Fourier.Component.Classical.gos, Fourier.Component.Classical.boundary, Fourier.Component.Classical.duality"
    manuscriptLocation := "references/GL3_local.tex, lem:Fourier-component-maps, lines 2121–2150"
    literatureLocation :=
      "Deligne, La conjecture de Weil I (1974), Théorème 2.8, Scholie 2.10 and 2.11, pp. 282–283, https://www.numdam.org/article/PMIHES_1974__43__273_0.pdf. Laumon (1987), 2.2.1 and Théorème 2.2.1.2, pp. 155–156, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf."
    role :=
      "Geometric cohomology of the lisse rank-one AS(p) on A¹, for any polynomial over a finite field of characteristic three and the standard nontrivial character. Use coefficients at 2 and the fixed complex comparison. Hc⁰ vanishes on the affine curve. Hc² consists of twisted geometric coinvariants, hence vanishes if the associated local character at infinity has no wild fixed vector. The kernel of Hc¹ → H¹ is an image of local invariants by localization at infinity, so the same hypothesis gives injectivity. Poincaré duality identifies the ordinary dimension with the compact dimension for −p. On P¹ the extension by zero has one boundary contribution, rank drop one plus the Swan conductor. Lean supplies the AS character via IsCharacter, the degree and nontrivial wild action, computes the dimensions and proves surjectivity via the dual polynomial." }

def sourceProjection : SourceCitation :=
  { leanDeclaration := "Fourier.Component.Classical.nearby, Fourier.Component.Classical.finite_projection"
    manuscriptLocation := "references/GL3_local.tex, prop:quartic-component-comparison and prop:conceptual-tame-compatibility, lines 2150–2386"
    literatureLocation :=
      "Laumon (1987), 2.4.2.1–3, pp. 162–163, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf. SGA 7 II, XIII 2.1.7.1 and 2.1.7.5, https://grothendiecksga.com/read/sga7/en/13-2.html. See Abbes–Saito, proof of 3.6 and §4.15, pp. 13 and 20–21 of https://arxiv.org/pdf/0809.0180, for finite direct image, projection formula and the local stalk. For the local character see wittReciprocity."
    role :=
      "At y=0 take geometric R¹Ψ of the finite direct image from vⁿ=T(y) of τ(y) times AS(f(y)+vB(y)/π^level), extended by zero at horizontal poles. The input for identification is Cover.presents plus the AS reciprocity law for the Laurent expansion of f. The residue field is finite of characteristic three, n and level positive prime to three, and τ tame. The source either has v=1 and target t=π^a with a congruent to one modulo three, or has target π unchanged and a single completed source field given by the minimal polynomial and generating element over the y-trait. The Fourier coordinate vB is a signed monomial in a uniformizer of that field, and the norm-pulled inducing line has the prescribed Swan conductor. Apply proper base change on the normalized traits and the projection formula for the kernel, using b or its inverse as local parameter according to its order. The zero special stalk identifies vanishing and nearby cycles in degree one. Finite target extension restricts the action on the same geometric fiber. Arbitrary unramified factors are constant lines and pass through by projection. No relation between the two transforms is supplied." }

def chartAdjunction : SourceCitation :=
  { leanDeclaration := "Fourier.Component.Classical.window, Fourier.Component.Classical.adjunction, Fourier.Component.Classical.empty_support, Fourier.Component.Classical.extend_natural"
    manuscriptLocation := "references/GL3_local.tex, lem:Fourier-component-maps and lem:component-equivariance, lines 2121–2229"
    literatureLocation :=
      "SGA 7 II, XIII 2.1.7.1–4, https://grothendiecksga.com/read/sga7/en/13-2.html. Abbes–Saito, §§4.15 (4.15.2) and 4.18, pp. 20–21 and 23–24 of https://arxiv.org/pdf/0809.0180, illustrate the maps and disjoint supports. The input here is ordinary open adjunction and proper base change, independent of their quadratic calculation."
    role :=
      "For a defined cyclic source as in sourceProjection, a tame line and a good affine blowup chart after finite extension, take the cohomology on the open with coefficients in the entire nearby-cycle complex. Proper base change identifies cohomology of the proper exceptional fiber with the original stalk. Extension by zero followed by restriction forgets supports. On a common refinement restriction from a disjoint open is zero. Transport commutes with extension when the open is preserved. Frame.Separate supplies the two principal ideals and nonintersection on a flat model and Frame.SameChart supplies equality of the two ideals over a common field. The disk tests for these hypotheses are Lean proofs." }

def sheetTransport : SourceCitation :=
  { leanDeclaration := "Fourier.Component.Classical.factors, Fourier.Component.Classical.direct_sum, Fourier.Component.Classical.transport, Fourier.Component.Classical.summand_natural"
    manuscriptLocation := "references/GL3_local.tex, prop:quartic-component-comparison, lem:component-equivariance, prop:conceptual-tame-compatibility, lines 2190–2386"
    literatureLocation :=
      "SGA 7 II, XIII 2.1.7.1–2, https://grothendiecksga.com/read/sga7/en/13-2.html. Berkovich, Vanishing cycles for formal schemes II, Theorem 3.1, as explicitly stated for constructible coefficients in Mieda, Variants of formal nearby cycles, Definition 4.34, p. 32, https://arxiv.org/pdf/1005.5616. See also ibid. Theorem 4.6, p. 19, for the formal comparison with constant coefficients."
    role :=
      "On the preceding smooth chart use the finite étale direct image restricted to the generic tube. Frame.Summand specifies a section, the derivative test, the projector on the distinguished root and inverse AS coordinate changes on the entire generic chart. The inclusion and projection of this summand induce maps on compact and ordinary cohomology. Projection after inclusion gives the compact-support comparison by naturality. Formal comparison applies on the separated finite type affine blowup chart completed along its closed fiber, with constructible finite coefficients at 2, then by passage to a lattice and inversion of 2. Smooth base change applies to the integral AS model. Use the same geometric bases for the extracted constant and tame lines on a frame, with their actions retained. Transport depends on the frame, tame line, group element and AS translation alone. Naturality is used for a preserved sheet over the same chart with the AS action equation and integral extension of both coordinate changes. These equations, the chart and the equality of translations for the two sources are checked in Lean. No rank, stability, bijectivity or comparison between the two sheet contributions is assumed." }

def tameOrbitInduction : SourceCitation :=
  { leanDeclaration := "Fourier.bh_surjective and Fourier.bh_iso"
    manuscriptLocation := "references/GL3_local.tex, prop:Weil-normalized-count, lines 3867–3892"
    literatureLocation :=
      "Bushnell–Henniart, The essentially tame local Langlands correspondence I (2005), Introduction §§2–3 pp. 685–686 and Appendix A.3, Theorem (A.3.1) pp. 708–709. https://doi.org/10.1090/S0894-0347-05-00487-X. Checked at https://paperzz.com/doc/7155076/the-essentially-tame-local-langlands."
    role :=
      "Over a nonarchimedean local field, any smooth irreducible complex Weil representation of dimension n prime to the residue characteristic is essentially tame. We use existence of an inducing quasicharacter on a separable degree n field, and the isomorphism test for two admissible pairs of this degree. The two norm tests in Fourier.Admissible are sufficient as described in tameFourierInduction. Lean derives total ramification, the inducing conductor, admissibility at the recovered conductor, the criterion on units and all cardinality formulas." }

def inverseFourier : SourceCitation :=
  { leanDeclaration :=
      "Fourier.Laumon.inverseCycles, inverse_equivalence, geometric_equivalence and inverse_monodromy"
    manuscriptLocation := "references/GL3_local.tex, prop:Weil-normalized-count, lines 3867–3892"
    literatureLocation :=
      "Laumon (1987), §§2.1.2.4–5, 2.4.2.3 and Theorem 2.4.3 (i)c, (ii)b–c, (iii)b–c, pp. 152 and 163–164, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf. Geometric stalks in SGA 7 II, XIII 2.1.3, https://grothendiecksga.com/read/sga7/en/13-2.html. Grothendieck monodromy in Benois §7.2.1 and Theorem 7.2.3(ii) p. 58, https://www.math.u-bordeaux.fr/~dbenoua/Documents/p-adic-Hodge-final.pdf."
    role :=
      "Same coefficients, finite k and nontrivial prime-field character as localFourier. On smooth finite-image simple targets, slope below one for zero and above one for infinity, the signed Tate-twisted inverse has rank |rank − Swan|, preserves Swan for smooth output and identifies subobject lattices. Its stalk has the monodromy kernel property in localMonodromy. Over the geometric traits the same equivalence tests isomorphism between the forward image and a target by testing isomorphism with the inverse image. Both inputs here have finite image, irreducible inertia and slopes in the functors’ domains. Restriction to inertia gives the geometric stalk since the defining cohomology is computed over the strict henselization. Lean proves simplicity, smoothness, both slope conditions and descent to unramified-twist orbits after finite normalization." }

def principalDuality : SourceCitation :=
  { leanDeclaration := "Full.principal_duality"
    manuscriptLocation := "references/GL3_local.tex, remark after thm:full-GL3-correspondence, lines 4130–4139"
    literatureLocation :=
      "Zelevinsky (1980), §1.1 Proposition (d), p. 170, https://www.numdam.org/item/ASENS_1980_4_13_2_165_0.pdf"
    role :=
      "Normalized induction for the partition (1,1,1) of GL₃ over a nonarchimedean local field commutes with smooth contragredients. For three smooth complex characters, induction of their inverses thus embeds in the algebraic dual with an invariant pairing. The Lean input retains just this injective equivariant linear map. The constant vector, cancellation of the half-modulus, quotient on the complex line, ordering, twists and the distinction from the monodromy block are proved in the project." }

def formalBoundaryRank : SourceCitation :=
  { leanDeclaration := "Fourier.RelativeBasis.Classical.generic_rank"
    manuscriptLocation := "references/GL3_local.tex, lem:character-evaluation-family, lines 1893–1915"
    literatureLocation :=
      "Bouthier–Česnavičius, arXiv:1908.07480, Theorem 2.3.4, p. 29. Deligne, SGA 4½, Théorèmes de finitude, 1.1 and 1.9, also Formality in the Deligne–Langlands Correspondence, IMRN 2024, Theorem 5.2, p. 6065. Stacks 0BTD for the inertia description."
    role :=
      "For a finite field k of characteristic three, take a continuous finite-image character of the punctured disk over k[x] with discrete abelian coefficients. Use its regular permutation representation over the invertible field of coefficients 𝔽₂. The henselization along v=0 and the completion k[x][[v]] are bounded henselian triples with I the unit ideal, v a nonzero divisor and identical quotients by vⁿ. The comparison on D(v) lets the finite cover descend by finite presentation to an étale neighborhood of the section. Constructibility and generic base change for the degree-zero direct image make the rank of boundary inertia invariants constant on a dense open and compatible with its vertical traits. Lean tests this rank on the delta function at the identity and deduces trivial generic inertia from vertical triviality." }

def formalBoundaryExtension : SourceCitation :=
  { leanDeclaration := "Fourier.RelativeBasis.Classical.purity, Fourier.RelativeBasis.Classical.trait"
    manuscriptLocation := "references/GL3_local.tex, lem:character-evaluation-family, lines 1893–1915"
    literatureLocation :=
      "Zariski–Nagata purity, SGA 1 X Theorem 3.1, Stacks 0BMB. Henselian specialization, Stacks 0BTD and 04GK, Lemma 10.153.7."
    role :=
      "The finite-image character over k[x][[v]][1/v] has discrete abelian coefficients and trivial generic boundary inertia. Its normalization is finite over the regular excellent ring k[x][[v]] and the sole missing height-one prime is (v), giving extension by purity. For a finite characteristic-three point y of the line, restriction of a finite character on the disk to the complete vertical trait factors through the residue action. A Weil element whose reciprocity value has order one acts by geometric Frobenius at the section. Lean constructs the signed cover and the transfers and proves all three parameter evaluations and their quotient." }

def polynomialCohomology : SourceCitation :=
  { leanDeclaration := "Fourier.PolynomialStalk.Classical.compact, Fourier.PolynomialStalk.Classical.asBreak, Fourier.PolynomialStalk.Classical.asBreak_eq, Fourier.PolynomialStalk.Classical.vanish, Fourier.PolynomialStalk.Classical.gos"
    manuscriptLocation := "references/GL3_local.tex, lines 1478–1514, 1559–1575 and 1688–1694"
    literatureLocation :=
      "Deligne, Weil I, Scholie 2.10, p. 283. Laumon 1987, (2.1.2.8), 2.2.1 and Theorem 2.2.1.2, pp. 154–156, Theorem 2.2.2.2 and the canonical extension, p. 157. Abbes–Saito 2010, §2.5 (2.5.1)–(2.5.5), arXiv:0809.0180 pp. 6–7. For the idèle description see Sutherland, MIT 18.785 Lecture 28 (2019), Theorem 28.4 and Remark 28.5 p. 5."
    role :=
      "Compactly supported cohomology on the geometric torus in u=1/X with geometric Frobenius, for the rank-one idèle character L tame at infinity tensored with the Artin–Schreier sheaf of −H for a polynomial H over the finite field. Use an auxiliary prime different from the characteristic and the complex comparison. A constant Weil factor may be separated. The Swan number at infinity is that of the AS factor. For a nontrivial additive character and positive degree prime to the characteristic it is the degree by the length-one pole formula (nonzero leading logarithmic differential). At zero AS is unramified. GOS on the projective line with two zero stalks gives the Euler characteristic. Degree zero vanishes by nonproperness and degree two by duality when the AS break is positive. Lean constructs the idèle character with the prescribed germ, verifies its principal relations and derives the dimension." }

def polynomialEuler : SourceCitation :=
  { leanDeclaration := "Fourier.PolynomialStalk.Classical.euler"
    manuscriptLocation := "references/GL3_local.tex, lines 1590–1625 and 1693–1739"
    literatureLocation :=
      "Grothendieck trace formula in Deligne, La conjecture de Weil I, (1.14.1)–(1.14.3) and (1.15), pp. 280–281, https://www.numdam.org/article/PMIHES_1974__43__273_0.pdf. For Artin–Schreier traces see Laumon, (1.1.3)–(1.1.4), pp. 139–140."
    role :=
      "Coefficient of degree d in the rank-one Euler product for the same torus sheaf when compact cohomology vanishes in degrees zero and two. The effective divisors are monic polynomials with nonzero constant coefficient, using factor multiplicities. The trace of H on each divisor must be supplied as the sum over its geometric roots. Lean proves this equality by Newton identities, reindexes the entire coefficient sum, recovers the signed Frobenius determinant and proves the ratio on the stalks without Laumon 3.5." }

def exactWeilConstants : SourceCitation :=
  { leanDeclaration := "Fourier.Invariants.epsilon_exact"
    manuscriptLocation := "references/GL3_local.tex, lem:Fourier-invariant-multiplicativity, lines 1445–1449"
    literatureLocation :=
      "Deligne, Les constantes des équations fonctionnelles des fonctions L (1973), Theorem 4.1 (1), p. 535, https://publications.ias.edu/sites/default/files/Number20.pdf."
    role :=
      "Ordinary complex smooth representations of a local Weil group in a short exact sequence, with a common nontrivial additive character and the same Haar measure, at s=0. Lean separately proves exactness on inertia invariants by averaging and combines the two determinants at additive conductor zero. This does not assert exactness of inertia invariants for arbitrary continuous adic representations." }

def exactFourierStalk : SourceCitation :=
  { leanDeclaration := "Fourier.Invariants.Classical.exact_stalk, Fourier.Invariants.Classical.rank, Fourier.Invariants.Classical.constant_twist"
    manuscriptLocation := "references/GL3_local.tex, lines 1434–1449 and 1858–1866"
    literatureLocation :=
      "Laumon, Transformation de Fourier (1987), Definition 2.4.2.3 and Theorem 2.4.3(i)a–b, pp. 162–163, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf. Use geometric vanishing cycles with their descent action and the projection formula for a constant line."
    role :=
      "On k((t)) over a finite field of characteristic p, take a nontrivial additive character of the prime field and smooth complex Weil modules. Apply the exact geometric (0,∞) functor with its natural Weil descent action to the two equivariant maps of a short exact sequence. Rank is dimension plus Swan. An unramified twist tensors the output by the same constant character. Lean proves multiplicativity of both Fourier determinants, agreement with the finite-image normalizations, tameness by induction on simple constituents, virtual descent and restoration of the unramified power." }

def finiteStationaryPhase : SourceCitation :=
  { leanDeclaration := "Fourier.Stationary.Geometric.generic, Fourier.Stationary.Geometric.branch, Fourier.Stationary.Geometric.stationary, Fourier.Stationary.Geometric.localization"
    manuscriptLocation := "references/GL3_local.tex, lines 1768–1790, including the linear specialization"
    literatureLocation :=
      "Laumon, Transformation de Fourier (1987), Proposition 2.3.3.1(iii), Lemma 2.4.2.1, Definition 2.4.2.3 and Theorem 2.4.3, pp. 160–164, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf. SGA 7 II XIII 2.1.7.1, https://grothendiecksga.com/read/sga7/en/13-2.html, and SGA 4 III XVII 5.2.8–10, pp. 63–64."
    role :=
      "The first two declarations name the generic action and each local vanishing cycles action. For a nontrivial prime-field character, the finite image under f of a ray line extended by zero at zero has the stationary direct sum. The polynomial has zero constant term, positive degree prime to the characteristic and separable germ of positive order. Proper base change indexes branches by source points even over coincident values. The equality is on traces of powers. The second trace equality is the localization triangle at a nonzero critical point of a separable polynomial. Its unramified line tensors both punctured and special terms by projection formula. The special fiber has one geometric point. Lean computes the excess rank, Frobenius and inertia determinants, products and cancellations." }

def stationaryDescent : SourceCitation :=
  { leanDeclaration := "Fourier.Stationary.Geometric.descent"
    manuscriptLocation := "references/GL3_local.tex, lines 1572–1580 and 1778–1789"
    literatureLocation :=
      "Laumon (1987), Corollary 2.3.1.3(i), Proposition 2.3.2.1(iii), Theorem 2.4.3(ii)b and §3.1.4 on local and global reciprocity, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf. SGA 4 III XVII 5.2.6–10, https://www.normalesup.org/~forgogozo/SGA4/17/17.pdf."
    role :=
      "Over a finite field take a ray line, a nontrivial additive character and a polynomial of positive degree prime to p. Tame source infinity gives a lisse transform on the torus with tame target zero. Global reciprocity for its determinant in the reciprocal variable gives a ray line. At −1 use the projection formula and compact base change, with vanishing of degrees zero and two supplied explicitly. Local reciprocity uses geometric Frobenius. Evaluation by the principal idèle, including the translated inertia factors, is proved in Lean." }

def residueDirectImage : SourceCitation :=
  { leanDeclaration := "Fourier.Stationary.Residue.push, Fourier.Stationary.Residue.fixed_orbit, Fourier.Stationary.Residue.cycles_orbit, Fourier.Stationary.Residue.epsilon_zero"
    manuscriptLocation := "references/GL3_local.tex, lines 1841–1853"
    literatureLocation :=
      "Langlands, On the Functional Equation of the Artin L-functions, §1, transfer and finite-index induction. Mackey restriction in coset coordinates, compare Conrad, Proposition 1.1, p. 1, https://math.stanford.edu/~conrad/210BPage/handouts/mackey.pdf. SGA 7 II XIII 2.1.7.1 and Laumon 2.4.2.3 for the finite direct image. Deligne, Les constantes des équations fonctionnelles des fonctions L, Theorem 4.1(3), p. 535, https://publications.ias.edu/sites/default/files/Number20.pdf."
    role :=
      "Finite coefficient-field embedding k → K, same Laurent parameter, smooth Weil modules. The two orbit inputs use ramification index one. Common inertia acts on the successive Frobenius cosets. Finite proper pushforward commutes with vanishing cycles for the same nontrivial prime-field kernel. The return element has reciprocity class t by transfer. Deligne induction applies to a difference of equal-dimensional modules with the additive character pulled back by trace. Lean proves the two signed determinant comparisons, the trace normalization and compatibility on the virtual difference." }

def stationaryTower : SourceCitation :=
  { leanDeclaration := "Fourier.Stationary.Tower.coordinates, Fourier.Stationary.Tower.transitivity"
    manuscriptLocation := "references/GL3_local.tex, lines 1805–1853"
    literatureLocation :=
      "Equal-characteristic structure theorem, Serre, Local Fields, II §§4–5, also Theorem 1.2.28, p. 12, https://server.mcm.ac.cn/~zheng/ant2.pdf. Langlands, On the Functional Equation of the Artin L-functions, §1 and proof of Lemma 2.2, pp. 8–9, https://publications.ias.edu/sites/default/files/on-the-functional-equation-of-the-artin-l-functions_rpl_2.pdf."
    role :=
      "A finite valued extension of k((t)) has a Laurent presentation. In a coefficient field and uniformizer its scalar map acts on constants by the displayed field embedding and sends t to a series of positive order. Transitivity is for a finite separable tower commuting with that field isomorphism and a continuous quasi-character pulled back along it. Lean derives separability of the series substitution, equality of the induced dimensions, and the induction identity." }

def virtualBrauer : SourceCitation :=
  { leanDeclaration := "Fourier.Stationary.brauer_zero"
    manuscriptLocation := "references/GL3_local.tex, lines 1855–1866"
    literatureLocation :=
      "Deligne (1973), Proposition 1.5 and Variantes 1.10(i), pp. 510 and 513, https://publications.ias.edu/sites/default/files/Number20.pdf. Compare Langlands, Theorem 2.1 and Lemma 2.2, pp. 7–9."
    role :=
      "Dimension-zero Brauer induction over ℂ for the class of a smooth finite-image representation minus its dimension times the trivial line. Inflate from a finite Galois quotient, using Galois correspondence and reciprocity for the one-dimensional characters. Deligne states generation by induced character differences explicitly. Langlands Lemma 2.2 states generation by induced characters. Lean proves triviality of the quotient on the generators and the trivial line, restores the unramified twist and computes the final scaling." }

def finiteCoefficientLattice : SourceCitation :=
  { leanDeclaration := "Fourier.Geometry.CoefficientStalk.stable_lattice"
    manuscriptLocation := "references/GL3_local.tex, lines 2044–2055"
    literatureLocation :=
      "Dore, Weil Sheaves, Stanford Weil II seminar, Lecture 19, Proposition 1.1.9, p. 3, https://math.stanford.edu/~conrad/Weil2seminar/Notes/L19.pdf."
    role :=
      "The continuous étale fundamental group representation on the geometric input over the torus is rational over a finite extension of ℚ₂. Enlarge it by μ₃. An invariant lattice yields a single integral basis. The constant Weil scalar disappears on geometric fibers." }

def finiteCoefficientStalks : SourceCitation :=
  { leanDeclaration := "Fourier.Geometry.CoefficientStalk.SGA.Hc, Fourier.Geometry.CoefficientStalk.SGA.support, Fourier.Geometry.CoefficientStalk.SGA.sections, Fourier.Geometry.CoefficientStalk.SGA.top, Fourier.Geometry.CoefficientStalk.SGA.perfect, Fourier.Geometry.CoefficientStalk.SGA.above_curve"
    manuscriptLocation := "references/GL3_local.tex, lines 2044–2055"
    literatureLocation :=
      "SGA 4 III XVII §§5.1.9, 5.2.6–10, 5.3.6, 6.1.2–3, pp. 56, 63–64, 66, 97, https://www.normalesup.org/~forgogozo/SGA4/17/17.pdf. XVIII 3.2.5–6, pp. 77–78, https://www.normalesup.org/~forgogozo/SGA4/18/18.pdf. Stacks Project 064N, 0656, 00NV for finite free representatives."
    role :=
      "Geometric compact cohomology on the torus with a lisse free integral lattice reduced to finite coefficients, tensored with the affine Artin–Schreier kernel. The compactifiable projection gives constructible support, parameter base change on geometric fibers, and a finite free model over a finite local ring computing derived coefficient change. Corollary 5.2.8.1 bounds cohomology in degrees at most two. Degree-zero sections vanish. For finite field coefficients of characteristic invertible on the curve, duality gives top cohomology as a quotient by geometric monodromy, hence by wild inertia. Lean proves the absence of wild coinvariants, residue exactness, concentration in degree one on the stated domains, freeness and ordinary coefficient change." }

def generalBlocks : SourceCitation :=
  { leanDeclaration := "Full.GeneralBlocks.uncentered_blocks"
    manuscriptLocation := "references/GL3_local.tex, L4000–4020, lem:WD-block-decomposition"
    literatureLocation :=
      "Tate §§4.1.4–4.1.5 and Henniart (1983) §§2.7–2.8 pp. 16–17, https://www.numdam.org/item/10.24033/msmf.295.pdf. For the general statement and exact coordinates see Definition 11.6.1 and Proposition 11.6.2, pp. 103–104, https://math.berkeley.edu/~apaulin/NumberTheoryNotes.pdf#page=103."
    role :=
      "Nonzero complex Frobenius-semisimple Weil–Deligne representations with smooth underlying Weil action over a nonarchimedean local field. Decomposition as a nonempty direct sum of positive length special blocks with irreducible smooth Weil factors, unique up to permutation and isomorphism. With basis e_j, the additional Weil character is norm^j and N takes e_j to e_(j+1) or zero on the last vector. Lean changes the twist on the Weil factor, proves uniqueness after centering and computes the dimension. This input is used only in the arbitrary-dimension supplement." }

def generalVariation : SourceCitation :=
  { leanDeclaration := "ManuscriptLocalAudit.DH81.artin_lower, ManuscriptLocalAudit.DH81.variation"
    manuscriptLocation := "references/GL3_local.tex, L229–273 and L400–415, thm:DH, refined Swan and tame restriction"
    literatureLocation :=
      "Deligne–Henniart, Invent. Math. 64 (1981), §§0.4–0.7 pp. 91–93 (Artin conductor in §0.5 p. 92), Theorem 4.6 and §§4.7–4.8 pp. 110–111, https://publications.ias.edu/sites/default/files/Number43.pdf."
    role :=
      "The Artin conductor of a smooth finite-dimensional complex Weil representation is at least the codimension of its inertia invariants. For a smooth V without wild-inertia invariants and a nontrivial continuous additive character, the inverse of the variation parameter has a lift t valid for every smooth A whose last break is less than half the first break of V, including tame A. Use A minus dim(A) copies of the trivial line. The tensor action is specified in actual coordinates. The factor is det(A)(t)⁻¹ for all complex s by unramified shift. The zero V case is immediate. Lean applies this statement to differences of equal dimension and to the tame permutation representation." }

def fourierLisseGerm : SourceCitation :=
  { leanDeclaration := "Fourier.LinearFamily.Classical.lisse_germ"
    manuscriptLocation := "references/GL3_local.tex, L1548–1579, lem:Fourier-cohomology-evaluation"
    literatureLocation :=
      "Laumon (1987), Définition 1.2.1.1 and §2.5.5, pp. 167–168, first two displays and following paragraph, https://www.numdam.org/article/PMIHES_1987__65__131_0.pdf#page=39. Compact base change and projection formula, SGA 4 XVII 5.2.6 and 5.2.9, https://www.normalesup.org/~forgogozo/SGA4/17/17.pdf."
    role :=
      "Finite base field of characteristic p, nontrivial additive character on the prime field, rank-one ray line in u = 1/X extended by zero at the origin and tame at infinity. An unramified twist makes the smooth input finite. Its torus Fourier action is lisse over a finite coefficient extension, tame at zero, and has the given local vanishing-cycle action at infinity. At y = −1 the compact stalk Frobenius includes the constant twist. Lean supplies the normalization, removes that twist, and proves the rank and determinant assertions separately." }

def weilQuotient : SourceCitation :=
  { leanDeclaration := "CloseFields.WeilTransport.deligne_quotient"
    manuscriptLocation := "references/GL3_local.tex, L4161–4166, lem:close-fields-Weil-transport"
    literatureLocation :=
      "Deligne (1984), §§3.5–3.7, Propositions 3.6.1 and 3.7.1. Checked in Ganapathy §2.1, pp. 5–6, (2.1)–(2.4), including (ii) and the paragraph following (2.4), https://arxiv.org/pdf/1305.6088#page=6. For exactness of epsilon factors over the complex numbers see Deligne (1973), Theorem 4.1(1), https://publications.ias.edu/sites/default/files/Number20.pdf#page=35."
    role :=
      "Fixed pointed triple of positive level n. The graph of the pullback of the quotient isomorphism has the nth upper subgroups as its two kernels and respects geometric reciprocity modulo the nth unit subgroups. It transports smooth finite-dimensional complex Weil representations trivial on those upper groups in both directions. For nontrivial additive characters of conductor ideal p agreeing on p^(1−n)/p the Artin epsilon factors agree for all complex arguments, by the unramified shift on simple factors and exactness. Lean derives uniqueness, degree, determinant, inertia invariants, Frobenius action and L-factors. This general supplement leaves the existing rank-three Deligne input in place." }

def wildLineVariation : SourceCitation :=
  { leanDeclaration := "ManuscriptLocalAudit.DH81.line"
    manuscriptLocation := "references/GL3_local.tex, L234–247, thm:DH"
    literatureLocation :=
      "Deligne–Henniart, Invent. Math. 64 (1981), §§0.2, 0.4–0.7 pp. 91–93, Theorem 4.6 and Lemma 4.7 p. 110, https://publications.ias.edu/sites/default/files/Number43.pdf."
    role :=
      "Wild line of conductor d+1 with d positive, smooth complex V with upper group d/2 acting trivially, nontrivial additive character. The reciprocal variation parameter is specified by the character on the truncated exponential through degree p−1 for inputs of order at least floor(d/2)+1. Use V minus dim(V) trivial lines and the unramified shift for arbitrary complex s. Lean proves the reduction to the ordinary linearizer." }

def inverseArtin : SourceCitation :=
  { leanDeclaration := "ManuscriptLocalAudit.inverse_formula"
    manuscriptLocation := "references/GL3_local.tex, L214–216, eq:epsilon-duality"
    literatureLocation :=
      "Česnavičius, Local factors valued in normal domains, Remark 1.4, §3.4 (3.4.1) and Corollary 5.11, pp. 2, 8, 14, https://arxiv.org/pdf/1312.3485. Also Bushnell–Henniart (2006) §29.4, Proposition (2)–(3), p. 190, https://doi.org/10.1007/3-540-31511-X, for the semisimple case."
    role :=
      "Smooth finite-dimensional complex Weil representation and nontrivial additive character with self-dual measures. At the central point the inverse formula pairs the original representation with the opposite additive character and its dual with the given character. In Remark 1.4 the two correction determinants multiply to q^(−dim V^I) and cancel the identical factor of (3.4.1). Lean derives the sign for the same additive character by scaling." }

def registry : List SourceCitation :=
  [weilQuotient, wildLineVariation, inverseArtin,
    generalBlocks, generalVariation, fourierLisseGerm,
    twistConjugacy, deligneHenniart, strictPerturbation, parameterAdjustment, minimalCharacters, fixedSpace,
    godementJacquet, localConverse, weilReciprocity, weilFactors, weilInertia, refinement,
    openNormalField, standardClassFactors, essentiallyTame, divisionComparison, centralScale,
    closeWeil, closeAuto, weilBlocks, artinSums, rankTwoInput,
    langlandsQuotients, langlandsFactors, principalDuality, vectorInduction,
    wittReciprocity, tameFourierInduction,
    localFourier, localMonodromy, inverseFourier, tameOrbitInduction,
    stationaryAtInfinity, fourierDeterminant,
    upperBreak, gaussLift, etalePaths, etaleGeneric, openChebotarev,
    arbitraryRankGJ, finiteDuality, relativeFourier, stationaryGerms, torusSource,
    relativeRestriction, boundaryInertia, boundaryPurity,
    formalBoundaryRank, formalBoundaryExtension, polynomialCohomology, polynomialEuler,
    exactWeilConstants, exactFourierStalk,
    finiteStationaryPhase, stationaryDescent, residueDirectImage, stationaryTower,
    virtualBrauer, finiteCoefficientLattice, finiteCoefficientStalks,
    affineComponents, sourceProjection, chartAdjunction, sheetTransport,
    froehlichQueyrut, quadraticNormCharacter, classicalArtinInduction,
    classicalThreePointRepresentations, stationaryQuadraticEvaluationCompletion,
    stationaryCorrection, stationaryCoordinateBridge, stationaryFieldFormalBridge,
    stationaryFiniteDVRDigits,
    stationaryPrimitiveTrace,
    stationaryCubicRootAssembly,
    correctionCharacter, correctionJetAssembly, strictParameterChange,
    strictBHParameterChangeInterface,
    strictIwahoriFiniteJet, strictIwahoriFiniteQuotientCompatibility,
    strictIwahoriQuotientAlgebra,
    boundaryIntegralBasis, boundaryInduction, boundaryFieldCorrection,
    tameDescent, boundaryHensel, section17, section17KochNormalizedCount,
    section17LaumonFourierCount, section17SwanRecovery,
    section17FiniteCarrierCounting, section17AutomorphicCountArithmetic,
    section17CharacterExtension, section17ClassicalDepth, section17ClassicalSimpleTypes,
    section17ConcreteCountAdapter,
    currentStationaryClosure,
    currentStrictIwahoriClosure, currentSection17ReducedClosure,
    boundaryResiduePlaneConstruction, trustedDVR]

theorem registry_nonempty : registry ≠ [] := by
  simp [registry]


end GL3LLC.CitedInputSources
