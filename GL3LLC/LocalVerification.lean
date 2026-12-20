import GL3LLC.LocalRayFactors
import GL3LLC.LocalTraceQuotient
import GL3LLC.LocalRelativeSections
import GL3LLC.LocalGeometricFamily
import GL3LLC.LocalHenselianComponents
import GL3LLC.LocalBoundaryWitness
import GL3LLC.LocalRegularClasses
import GL3LLC.LocalGeneralClassification
import GL3LLC.LocalMaximalTypes
import GL3LLC.LocalNormAllRanks
import GL3LLC.LocalRayIdentification
import GL3LLC.LocalDeterminantTorsors
import GL3LLC.LocalTypeScalars
import GL3LLC.LocalFixedPrime
import GL3LLC.LocalChartWitness
import GL3LLC.LocalAppendixFourier
import GL3LLC.LocalFull
import GL3LLC.LocalAppendix
import GL3LLC.LocalDyadic
import GL3LLC.LocalStandardTwo

/-!
# Local GL₃ correspondence and manuscript index

Run `lake build GL3LLC.LocalVerification` or the default `lake build`.
Primary theorem: `GL3LLC.PureLocal.Full.full_GL3_correspondence`.
The older development and comparison theorems remain available.
Use the declarations listed here when citing the local argument.

The line numbers refer to GL3_local.tex (106 pages), SHA-256
7c305f0bd1b9426d252dc5d917667604baed939e2b0c306bc066cc5fcd0f344f.
It combines the 102-page local revision (f184b31dd369bdee...) and the
89-page proof revision (8670eb0250447d0c...). ManuscriptAudit.lean
continues to refer to references/GL3_local.tex.

## Scope

The 101 entries are the main theorem, 17 other theorems, 29 propositions,
50 lemmas, one corollary and three remarks in the TeX file above.
The checked list contains 707 distinct declarations. Its 258 external
inputs count individual Lean constants, including definitions of objects
and normalizations. Multiple entries may refer to the same source.
The full correspondence uses 192 of these inputs. Both counts exclude
the three foundational axioms.

The default build includes this check. In Section 7 the former three
tables, compact coefficient and finite functional equation are proved.
The review boundary is the source interpretation of the listed local
inputs, in particular the choice of finite and compact induction models
and the Laurent conventions below. A change of manuscript requires a
fresh comparison of the affected rows with their Lean statements.

Each row collects the declarations supporting a result or a mathematical
remark. The checks compare endpoint types, forbid admissions and restrict
the transitive dependencies. They do not parse the prose of the paper
or certify the attribution of a theorem. A formulation of a cited
theorem in the project's coordinates is a trust commitment. Review the
declarations themselves, including the data structures in their types.

* 4.1 and 4.2 use the independent parametrizations and norm twists.
  LocalPair.correct twists by the pullback of the discriminant. LocalRam
  computes the induction constant by a Swan-one character and proves the
  comparison by the finite trace and reduction to minimal depth.
* 7.1 uses the stabilizers on both sides of the pair parametrizations.
  7.2 through 7.4 include the concrete truncated ring, transverse sum,
  finite character sum and passage from the compact coefficient to the
  standard factor. The original finite character formulas, induction
  models and the ordinary local functional equation are the inputs.
* 10.8 uses stationary phase. For 11.1 use affine-line detection by
  Kummer and Artin–Schreier theory. The determinant families include
  the general coefficient version of 11.5. The equal-characteristic
  construction uses the Fourier calculation independently of the appendix.
* 17.4 uses the Galois count of Koch in characteristic zero, after
  general position and finite image. In equal characteristic use the
  Fourier count. The proof of 18.1 by homogeneous chains remains separate.
* 18.2 uses the local proof of BH06, Theorem 33.4. The manuscript replaces
  §§30.7–30.9 by the local constants of §2 and §48.5 by Dyadic.root.
  The latter is a separate proof, checked below without external inputs.
  The rank-two classification itself is still a cited theorem.
* 18.6 uses ordered segments and common twists. The count of column
  Hermite representatives supplies the convergence bound and determinant
  integral in both the manuscript and the formal proof.
  The quotient pole uses a translation in the ninth matrix coordinate.
  The rank-two calculation covers two inducing characters.
* A.1 includes a direct finite-sum proof for lines at every conductor
  exponent up to the level. All ranks still use Deligne's local comparison
  of truncated Weil groups and factors. A.3 uses the new Fourier graph.

## Statement comparison for the combined manuscript

The index covers the 101 entries of the combined manuscript. Some rows
have both an earlier special case and a more general proof. These are
the declarations to use for the general statements.

* The main theorem in Full.General.Proper.main uses exclusion of
  subquotients of normalized proper parabolic induction. The equivalence
  with vanishing Jacquet modules transports the original correspondence,
  including all twists and nontrivial additive characters. The full
  Weil–Deligne correspondence is at 5099.
* 5.1–5.3 use LocalTypes. Recursive simple characters, their normalizers,
  Heisenberg theory and the classification by extended maximal types are
  classical inputs. The finite quotients use a common residue basis.
  Scalar extension is constructed by agreement on the intersection.
  At level zero the value on a scalar prime element is arbitrary.
  For any extension of the minimal cubic Heisenberg representation,
  restriction of a nonzero intertwiner proves the required containment.
  The opposite containment, the fixed vector, the conductor, exhaustion
  and equivalence up to conjugacy are in the row for 5.3. At 6.4 use
  any_rank for the determinant twist of the standard factor.
* 7.2 includes the integral trace-orthogonal quotient, its two skew
  coordinates and descent of the determinant character through this
  quotient. See integral_transverse_sum.
* 10.2 uses idèle coordinates on the reciprocal torus. RayLine.identify
  compares the two local characters and all closed-point values of any
  three factors with the specified root actions. The principal-idèle
  relation is part of the ray-line model. For 10.3 cohomology_fixed
  applies the finite-source Fourier theorem at the given comparison and
  transports the unramified twist by the projection formula. The older
  existential lisse_germ is excluded from this index.
* 11.2–11.3 use finite étale frame torsors on schemes up to equivariant
  isomorphism. Work near the section where it is closed. Pull back to
  the formal parameter, evaluate at constant order, and use compatible
  reductions for integral coefficients. In 11.5 proposition_11_5_torsors
  retains both determinant quotients and the fixed contributions. The
  geometric bound uses upper ramification groups over algebraically
  closed residue fields, including the geometric generic fibre. The
  continuous part has a stable lattice. Its finite frame torsors pull
  back to arbitrary schemes and their monodromy is identified on
  integral affine charts. The unramified Weil scalar is kept separately.
* 12.1 uses the two open adjunctions and smooth base change on a scheme
  with the specified affine component. For 12.2 the same chart retains
  the centering and scale. For 12.3 Realization uses proper-fibre
  coordinates for local Fourier cohomology, with locality and the
  compact-support identification in the Weil category. Invariance of
  the integrand isomorphism gives a morphism with descent. The component
  map is defined by adjunction and the three linear intertwining
  identities are proved. The six operations and their standard
  comparison isomorphisms remain external geometry.
* 14.4–14.5 and 15.7 keep the indicated uniformizer, companion and
  primed root. The conclusions apply to every compatible choice.
  For 16.2 and A.3 the sharp comparison uses the Fourier realization
  and common Deligne graph at the same level.
* 18.1 retains the homogeneous-chain proof. At 18.2 the source
  attribution below supersedes the older comment in SmallRankInputs.
  Full.General.classification at 18.3 allows arbitrary positive total
  rank. At 18.6 use Factors.rank_two for the unique twisted quotient
  calculation and Factors.rank_three for multiplicities of the primal
  and dual roots before specialization. The old complex-valued
  evaluations use Lean's total inverse at poles.
* A.2 uses regular_type_bijection on all regular type classes,
  with induction, central scalars and twist compatibility. The count
  applies at each prescribed nonzero central value.

## Conventions for Section 7

* Lemma 7.2 uses the variables x and y in the displayed matrix. Thus
  the coefficient of the square of Frobenius is the square of Frobenius
  applied to y. The trace of xy enters with a minus sign. At depth a
  in the first variable, translation at depth M-1-a in the second
  cancels the row. The terminal rectangle has a+d=M and d≤a+1.
* For Lemma 7.3, the character is that of the dual twisted type.
  The scalar table uses the two principal congruence depths h and j
  in the paper (both set to one for the inflated residue-field type).
  See LocalUnram.InducingTable for the coordinate and character data.
  The proof deduces uniqueness from the split entries, and uses the
  character on the deeper subgroup to remove the off-diagonal factor.
* For Proposition 7.4 take f(g⁻¹) on K to be the dual character, without
  dividing by the dimension. A matrix coset modulo the Mth power of the
  maximal ideal has additive measure q^(-9M). On the shell π^(n-M)K,
  the central factor of the dual coefficient is ω(π)^(M-n), and the
  determinant weight is q^(3(M-n)(2-s)). Each multiplicative coset
  has the same measure on either side. Cancelling it gives the
  finite functional equation. The proof specializes it to the point
  mass at the identity, having proved vanishing for n>0. The remaining
  power before the matrix sum is q^(-9M+3M(2-s)), as in the paper.

## Sources

ManuscriptAudit and ManuscriptAlignment record the earlier references.
For this version use the following local sources. The declarations below
give the precise hypotheses, conductors and coefficient conventions.

* LocalTypes uses BK93 Chapters 3, 5, 6, (8.4.1) and Bus14 §§3–4,
  6, 9 for the recursive simple-character data, group descriptions,
  extensions, tensor classification and conjugacy. BH14 §2.1 gives
  the conductor of a simple stratum. The inclusion of the centre follows
  from the intertwining criterion.
* RayLine uses the tame Hilbert symbol in Serre, Local Fields XIV §2
  and reduced Artin–Schreier–Witt reciprocity as in Abbes–Saito §2.5,
  (8.11.3). LinearFamily uses the projection formula of SGA 4 XVII and
  the finite-source Fourier comparison in Lau87 §2.5.5.
* For Proposition 11.5 use Takeuchi, IMRN 2023, Definition 3.3 and
  Proposition 3.4(1)–(4), pp. 14641–14642. For Geometry.Classical.restrict_zero
  use (2) for finite extension of constants and (4) for Tor amplitude.
  For the two compact families use Lau81 Theorem 2.1.1 and Corollary
  2.1.2, SGA 4 XVII 5.2.6, 5.2.8–10, 5.3.6, 6.1.2–3 and XVIII 3.2.5–6.
* RelativeSection uses SGA 1 V for finite étale monodromy, smooth
  formal coordinates along a section (Stacks 0638, 062Z, 0AIX and
  Bhatt, Algebraization and Tannaka duality, Theorem 1.1), and finite
  local reciprocity. Adic.ClassicalInput.swan_open is the strict
  superlevel formulation of Lau81 Theorem 2.1.1(i), Remark 2.1.3.
  For Component.Henselian use SGA 4 XVII and SGA 7 II XIII. The
  category data in each type specify the comparison being used.
* Full.General uses BZ77 §§2.3–2.4 for Jacquet modules, the local
  standard-module classification (Tadić §5 and Kon03 §§2–3), and
  Zel80 §§4, 9 for adjacent intertwiners and the principal series.
* GodementJacquet.local_converse is JPSS79 Lemma 7.5.3, p. 210, with
  Propositions 7.5.1–2 and Theorem 7.4.
* RankThree.BH.induction_irreducible, induction_parametrization, naive
  and naive_scalar use BH05I Appendix A.2–3, §2.3 and Proposition 2.4(2).
  LocalPair.naive_twist is Proposition 2.4(3). The lifting in BH96 §§7
  and 9 and the type classification in BK93 supply the local inputs.
* LocalRam.ClassicalInput.local_type uses BH96 (7.1), (7.8), BK93 §§5.1–2
  and BH05I §2.3, including normalization of the extension.
  LocalRam.ClassicalInput.variation uses DH81 §0.2, Theorem 4.6, Lemma 4.7.
* LocalUnram.ClassicalType.finite_construction fixes the untwisted
  representation of the primitive character, its dual irreducibility,
  its residue-field dimension, and the action on Teichmüller units
  after removing the tame character. See Steinberg, Canadian J. Math. 3
  (1951), p. 230, and AOPS10 §5.2, Lemmas 5.5–6 and Theorem 5.9.
  The value off the scalar Teichmüller units is one since n = 3.
  Wild.tame_det descends the action to Γ and applies wild_determinant.
  Wild.normalized proves finite p-power order on the inducing group
  by computing the kernels of both reductions.
* induced_basis records induction with a basis indexed by the cosets
  of the preimage of the torus at level ⌊r/2⌋ and a basis of the
  Heisenberg representation. Its dimension is q^((j-h)(9-3)/2) by
  AOPS10 Lemma 5.5. TypeDegree.count computes the index.
* original_values is the untwisted dual character on the regular
  cubic torus, Steinberg p. 230 and AOPS10 Theorem 5.9(2).
  original_green is the rest of Steinberg's finite-field row.
  Kondo63, Theorem on p. 245 and proof in §2.2, provides a check
  on the result. Kondo's Gauss sum identity is not an input.
  original_weights states strong cuspidality on the last layer
  in a weight basis, AOPS10 Theorem 5.10(1).
* original_model uses the untwisted dual of the induced representation
  in the coset basis, the central action and the principal character
  of AOPS10 §5.2, (5.3) and Lemma 5.5. The reduction and block action
  spell out inflation and induction. For M > r the scalar restriction,
  skew coordinates, spanning and evaluation are proved in Lean.
* At level one, green_row verifies the two parts of Green's character
  table. bh_level_one is BH05I (2.2.1) for any realization of that row.
  At positive depth, finite_induction gives the finite induction from
  T_r K^h and its simple restriction (AOPS10 §5.2, (5.3), Lemmas 5.5–6,
  (5.7)–(5.8)). bh_positive is the minimal unramified specialization of
  BH05I §2.3, Lemmas 1–3 and the construction before Proposition 2.3.
  Its only induction is from the smaller group. The use of the prescribed
  simple character in these coordinates and the fact that the centralizer
  lies in that subgroup are part of this local specialization.
  Compact.Jone_iff, strip, determinant_lift, scalar_action and tame_unique
  compare the inducing data. Compact.transitive is the equivalence by
  evaluation at the identity, with its inverse using lifts from the finite
  quotient. ClassicalType.compact_induction proves the identification for
  each uniformizer. normalized_model passes to the double dual.
  Model.coefficient and ClassicalType.twist_compact give the coefficients
  for all determinant twists. The positive-depth comparison
  with the finite G_r-type is proved in Lean.
* LocalUnram.GJ.theorem_3_3 is GJ72 Chapter I, (3.1)–(3.2), Theorem
  3.3(1),(2),(4), pp. 29–31, Propositions 5.1(3), 5.11, pp. 56, 71.
  The two L-factors equal one. The input is the single-coefficient
  Laurent form of the local equation with the standard epsilon factor.
  GJ.laurent_equation proves linearity and specializes the sign and
  shifts. LocalUnram.functional_equation deduces the quotient formula.
* AffineEtale.Local.kummer and artinSchreier use the two classical
  sequences on the affine line, with constant units, trivial Picard
  group and vanishing higher cohomology of the structure sheaf.
* RankThree.LocalCount.koch_general_position uses Koch80 Theorem 5.9,
  p. 267, the Galois count in §§4–5 with determinant normalized at π.
* RankTwo.bushnell_henniart uses BH06 §§33.4, 34.4, 50.3–6 and 52.1–7
  with the replacements above. Full.classification uses Kon03 Corollary
  3.2 and Theorem 3.5 and Zel80 Theorem 9.7(a).
* In Full.LocalStandard, datum and the class identifications fix conventions.
  GJ72 Theorem 3.3 supplies the fractional-ideal tests and the obstruction
  to a pole under absolute convergence. The rectangle uses additive
  coordinates. Dro26 Lemmas 2.10.4 and 5.3.1 give the subquotient and
  induction statements for the two parabolics, flags and principal series.
  Wal03 §I.3, p. 243, Theorem I.4.1 and Corollary I.4.2, p. 245,
  supply the opposite embedding and pairing. The modulus in I.4.1
  converts the normalized action to coinvariants. See JPSS79 §6.2.6
  for transpose inverse and Zel80 §§1, 3, 4, 9 for the exact induction
  maps, unlinked segments, Steinberg and square integrability.
* CloseFields.WeilTransport.deligne_quotient
  uses Del84 Theorem 2.8, §§3.4–5 and Propositions 3.6.1, 3.7.1 with
  Lemma 3.7.2 and the local constants as specified in A.1.
-/

namespace GL3LLC.LocalVerification

open Lean Elab.Command

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let rows : Array (Nat × Array Name) := #[
    -- Main Theorem
    (77, #[
      ``GL3LLC.Full.General.Proper.supercuspidal_iff,
      ``GL3LLC.Full.General.Proper.classEquiv,
      ``GL3LLC.Full.General.Proper.main,
      ``GL3LLC.RankThree.Direct.supercuspidal,
      ``GL3LLC.RankThree.Correspondence,
      ``GL3LLC.RankThree.Match,
      ``GL3LLC.RankThree.StandardMatch,
      ``GL3LLC.RankThree.additive_independence,
      ``GL3LLC.RankThree.Correspondence.twisted_factors ]),
    -- prop:induction-duality
    (201, #[
      ``GL3LLC.LocalWeil.determinant_induced,
      ``GL3LLC.LocalWeil.epsilon_vector_induced,
      ``GL3LLC.ManuscriptLocalAudit.trace_different,
      ``GL3LLC.ManuscriptLocalAudit.artin_vector_induced,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.ManuscriptLocalAudit.virtual_induction,
      ``GL3LLC.ManuscriptLocalAudit.duality,
      ``GL3LLC.LocalWeil.lineEpsilon_one_half,
      ``GL3LLC.ManuscriptLocalAudit.epsilon_exponent,
      ``GL3LLC.RankThree.AutoClass.epsilon_normalized ]),
    -- thm:DH
    (240, #[
      ``GL3LLC.ManuscriptLocalAudit.DH81.variation,
      ``GL3LLC.ManuscriptLocalAudit.determinant_one,
      ``GL3LLC.DeligneHenniart.exists_coefficient,
      ``GL3LLC.ManuscriptLocalAudit.DH81.line,
      ``GL3LLC.ManuscriptLocalAudit.line_twist ]),
    -- cor:rsw
    (260, #[
      ``GL3LLC.ManuscriptLocalAudit.refined_swan,
      ``GL3LLC.ManuscriptLocalAudit.inverse_order,
      ``GL3LLC.ManuscriptLocalAudit.inverse_unique,
      ``GL3LLC.ManuscriptLocalAudit.inverse_tame,
      ``GL3LLC.ManuscriptLocalAudit.inverse_tame_restriction ]),
    -- lem:single-break
    (291, #[
      ``GL3LLC.LocalWeil.single_break,
      ``GL3LLC.LocalWeil.determinant_swan_le,
      ``GL3LLC.LocalWeil.distinct_break_twist,
      ``GL3LLC.RankThree.Match.twist ]),
    -- thm:converse
    (306, #[
      ``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.ManuscriptLocalAudit.local_converse ]),
    -- lem:rank-one-finite-formula
    (314, #[
      ``GL3LLC.Fourier.rank_one_finite_formula,
      ``GL3LLC.Fourier.finiteGaussSum_norm_sq ]),
    -- lem:stationary
    (334, #[
      ``GL3LLC.DeligneHenniart.exists_coefficient,
      ``GL3LLC.StationaryEvenLocalConstant.deltaFinite_eq_linearizer_even,
      ``GL3LLC.ManuscriptLocalAudit.stationary_odd,
      ``GL3LLC.ManuscriptLocalAudit.inverse_line ]),
    -- lem:sep-induction-constant
    (367, #[
      ``GL3LLC.CubicInductionConstant.langlandsConstant_eq_deltaFinite_det ]),
    -- lem:coprime-local-descent
    (389, #[
      ``GL3LLC.ManuscriptLocalAudit.cubic_inverse_order,
      ``GL3LLC.ManuscriptLocalAudit.galois_epsilon_congruence,
      ``GL3LLC.ManuscriptLocalProofs.henniart_congruence,
      ``GL3LLC.ManuscriptLocalProofs.gaussian_trace,
      ``GL3LLC.ManuscriptLocalProofs.galois_epsilon_congruence ]),
    -- prop:cubic-source-congruence
    (418, #[
      ``GL3LLC.ManuscriptLocalAudit.g_fourth,
      ``GL3LLC.CubicSourceUnits.quasiChar_pow,
      ``GL3LLC.ManuscriptLocalAudit.cubic_source_congruence ]),
    -- lem:tame-local-constant-restriction
    (428, #[
      ``GL3LLC.ManuscriptLocalAudit.wild_fixes,
      ``GL3LLC.ManuscriptLocalAudit.tame_induction_formula,
      ``GL3LLC.ManuscriptLocalAudit.tame_restriction,
      ``GL3LLC.ManuscriptLocalAudit.lambda_fourth ]),
    -- lem:general-inertia
    (467, #[
      ``GL3LLC.LocalWeil.irreducible_inertia,
      ``GL3LLC.LocalWeil.no_unramified_self_twist,
      ``GL3LLC.LocalWeil.irreducible_wild_of_inertia,
      ``GL3LLC.LocalWeil.exists_finite_unramified_twist,
      ``GL3LLC.LocalWeil.finite_image_of_finite_determinant ]),
    -- lem:general-self-twists
    (489, #[
      ``GL3LLC.SelfTwist.pow_finrank,
      ``GL3LLC.SelfTwist.card_le,
      ``GL3LLC.SelfTwist.basis,
      ``GL3LLC.SelfTwist.exists_nondegenerate_pairing ]),
    -- prop:general-determinant-descent
    (518, #[
      ``GL3LLC.DeterminantDescent.exists_unique,
      ``GL3LLC.DeterminantDescent.descent,
      ``GL3LLC.LocalWeil.determinant_descent ]),
    -- prop:admissible-pair-parametrizations
    (558, #[
      ``GL3LLC.RankThree.Admissible,
      ``GL3LLC.RankThree.pairWeilEquiv,
      ``GL3LLC.RankThree.pairAutoEquiv,
      ``GL3LLC.RankThree.BH.naive_scalar ]),
    -- thm:prime-to-three-supercuspidal
    (579, #[
      ``GL3LLC.RankThree.AutoClass.tame,
      ``GL3LLC.RankThree.WeilClass.tame,
      ``GL3LLC.RankThree.Direct.tame_local,
      ``GL3LLC.RankThree.Direct.tame_factors,
      ``GL3LLC.RankThree.Direct.pair_image,
      ``GL3LLC.RankThree.StandardMatch.change,
      ``GL3LLC.RankThree.standardL_twist,
      ``GL3LLC.RankThree.LocalPair.localEquiv,
      ``GL3LLC.RankThree.LocalPair.rectify_involutive,
      ``GL3LLC.RankThree.LocalPair.localEquiv_parameter,
      ``GL3LLC.LocalRam.compare,
      ``GL3LLC.LocalRam.induction_constant ]),
    -- prop:simple-character-extensions
    (996, #[
      ``GL3LLC.LocalTypes.stratum_groups,
      ``GL3LLC.LocalTypes.Stratum.reductions,
      ``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.AutomorphicCubic.mem_simple_iff,
      ``GL3LLC.AutomorphicCubic.even_type_line ]),
    -- thm:all-supercuspidals
    (1015, #[
      ``GL3LLC.LocalTypes.glue,
      ``GL3LLC.LocalTypes.Stratum.scalar_extension,
      ``GL3LLC.LocalTypes.center_mem,
      ``GL3LLC.LocalTypes.compact_classification,
      ``GL3LLC.LocalTypes.positive_extension,
      ``GL3LLC.LocalTypes.zero_extension,
      ``GL3LLC.LocalTypes.classification,
      ``GL3LLC.LocalTypes.classification_iff,
      ``GL3LLC.LocalTypes.scalar_induction,
      ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.AutomorphicCubic.adapted_supercuspidal,
      ``GL3LLC.AutomorphicCubic.central_character ]),
    -- prop:minimal-cubic-types
    (1028, #[
      ``GL3LLC.LocalTypes.extension_type,
      ``GL3LLC.LocalTypes.every_extension,
      ``GL3LLC.LocalTypes.extension_conjugacy,
      ``GL3LLC.LocalTypes.minimal_iff,
      ``GL3LLC.CubicParameter.exists_simple,
      ``GL3LLC.CubicParameter.swan_iff,
      ``GL3LLC.CubicParameter.minimal_cubic_types,
      ``GL3LLC.AutomorphicCubic.adapted_dimension,
      ``GL3LLC.ManuscriptLocalAudit.simple_dimension,
      ``GL3LLC.AutomorphicCubic.adapted_exists_fixed,
      ``GL3LLC.ManuscriptLocalProofs.minimal_cubic_types,
      ``GL3LLC.Aligned.minimal_cubic_types ]),
    -- prop:imprimitive-list
    (1054, #[
      ``GL3LLC.LocalWeil.irreducible_induced_iff,
      ``GL3LLC.LocalWeil.induced_iso_iff_of_galois,
      ``GL3LLC.ManuscriptLocalAudit.cubic_different,
      ``GL3LLC.ManuscriptLocalAudit.cubic_induction ]),
    -- prop:primitive-rank-one
    (1081, #[
      ``GL3LLC.ManuscriptLocalAudit.primitive_rank_one,
      ``GL3LLC.LocalWeil.wild_cyclic_conductor ]),
    -- lem:even-adapted-character-model
    (1149, #[
      ``GL3LLC.InvariantCubicPlane.existsUnique_invariant_line,
      ``GL3LLC.InvariantCubicPlane.lagrangian,
      ``GL3LLC.IwahoriQuadraticCharacter.phase_mul,
      ``GL3LLC.IwahoriQuadraticCharacter.nondegenerate,
      ``GL3LLC.PlaneEigenvector.occurs,
      ``GL3LLC.AutomorphicCubic.even_type_line,
      ``GL3LLC.ManuscriptLocalProofs.plane_inverse_image,
      ``GL3LLC.ManuscriptLocalProofs.plane_orthogonal,
      ``GL3LLC.ManuscriptLocalProofs.principal_extension,
      ``GL3LLC.ManuscriptLocalProofs.even_type_line ]),
    -- lem:adapted-character-parametrization
    (1196, #[
      ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.AutomorphicCubic.simple_restriction,
      ``GL3LLC.AutomorphicCubic.adapted_exhaustion,
      ``GL3LLC.AutomorphicCubic.exists_induction_of_agrees,
      ``GL3LLC.AutomorphicCubic.unique_field_character,
      ``GL3LLC.AutomorphicCubic.central_character ]),
    -- thm:general-automorphic-factors
    (1223, #[
      ``GL3LLC.IwahoriDeterminantPhase.exists_twistCoefficient,
      ``GL3LLC.AutomorphicCubic.shift_order,
      ``GL3LLC.AutomorphicCubic.automorphic_factors,
      ``GL3LLC.AutomorphicCubic.all_automorphic_twists,
      ``GL3LLC.AutomorphicCubic.center_eq,
      ``GL3LLC.IwahoriVolume.volume,
      ``GL3LLC.AutomorphicCubic.odd_value,
      ``GL3LLC.AutomorphicCubic.normalized_core_sum,
      ``GL3LLC.AutomorphicScalarSum.linear_cube ]),
    -- lem:norm-pullback-local-constants
    (1337, #[
      ``GL3LLC.NormPullbackConstants.any_rank,
      ``GL3LLC.NormPullbackConstants.norm_trace_baseChange,
      ``GL3LLC.NormPullbackConstants.norm_trace_power,
      ``GL3LLC.NormPullbackConstants.conceptual,
      ``GL3LLC.NormPullbackConstants.epsilon_half ]),
    -- thm:unramified-cubic-pairing
    (1376, #[
      ``GL3LLC.LocalWeil.unramified_orbit,
      ``GL3LLC.RankThree.weilEquiv,
      ``GL3LLC.RankThree.LocalPair.orbitEquiv,
      ``GL3LLC.RankThree.LocalPair.unramified_cubic_pairing,
      ``GL3LLC.RankThree.LocalPair.unramified_all_twists,
      ``GL3LLC.RankThree.LocalPair.unramified_graph,
      ``GL3LLC.RankThree.LocalPair.number_congr ]),
    -- lem:unramified-transverse-sum
    (1535, #[
      ``GL3LLC.LocalUnram.Skew.Frame.cross_perp,
      ``GL3LLC.LocalUnram.Skew.Frame.zero_diagonal,
      ``GL3LLC.LocalUnram.Skew.Frame.of_perp,
      ``GL3LLC.LocalUnram.Skew.transverseEquiv,
      ``GL3LLC.LocalUnram.Skew.det_unit,
      ``GL3LLC.LocalUnram.Skew.det_eval,
      ``GL3LLC.LocalUnram.Skew.det_congr,
      ``GL3LLC.LocalUnram.Skew.integral_transverse_sum,
      ``GL3LLC.LocalUnram.Jet.transverse_sum,
      ``GL3LLC.LocalUnram.DVR.transverse_sum ]),
    -- lem:unramified-matrix-Gauss
    (1595, #[
      ``GL3LLC.LocalUnram.Top.nonscalar,
      ``GL3LLC.LocalUnram.Top.minimal_twist,
      ``GL3LLC.LocalUnram.primitive,
      ``GL3LLC.LocalUnram.wild_determinant,
      ``GL3LLC.LocalUnram.ClassicalType.trace_inflate,
      ``GL3LLC.LocalUnram.ClassicalType.inflate_irreducible,
      ``GL3LLC.LocalUnram.ClassicalType.det_embed,
      ``GL3LLC.LocalUnram.ClassicalType.torus_twist,
      ``GL3LLC.LocalUnram.ClassicalType.det_act,
      ``GL3LLC.LocalUnram.TypeDegree.count,
      ``GL3LLC.LocalUnram.Weights.trace,
      ``GL3LLC.LocalUnram.torusWeight,
      ``GL3LLC.LocalUnram.no_fixed_matrix,
      ``GL3LLC.LocalUnram.Jordan.fieldTable,
      ``GL3LLC.LocalUnram.Residue.field_table,
      ``GL3LLC.LocalUnram.EllipticCoord.table,
      ``GL3LLC.LocalUnram.Skew.frame,
      ``GL3LLC.LocalUnram.Skew.span,
      ``GL3LLC.LocalUnram.Skew.Induced.block,
      ``GL3LLC.LocalUnram.Skew.Chart.table,
      ``GL3LLC.LocalUnram.Skew.Chart.translation,
      ``GL3LLC.LocalUnram.ClassicalType.construction,
      ``GL3LLC.LocalUnram.ClassicalType.original_degree,
      ``GL3LLC.LocalUnram.ClassicalType.dual_irreducible,
      ``GL3LLC.LocalUnram.ClassicalType.trace_twist,
      ``GL3LLC.LocalUnram.ClassicalType.regular_values,
      ``GL3LLC.LocalUnram.ClassicalType.strong_cuspidal,
      ``GL3LLC.LocalUnram.ClassicalType.green,
      ``GL3LLC.LocalUnram.ClassicalType.regular_table,
      ``GL3LLC.LocalUnram.ClassicalType.cuspidal,
      ``GL3LLC.LocalUnram.ClassicalType.elliptic,
      ``GL3LLC.LocalUnram.ClassicalType.inducing_model,
      ``GL3LLC.LocalUnram.ClassicalType.scalar,
      ``GL3LLC.LocalUnram.ClassicalType.scalar_restriction,
      ``GL3LLC.LocalUnram.ClassicalType.finite_type,
      ``GL3LLC.LocalUnram.ClassicalType.matrix_gauss_explicit,
      ``GL3LLC.LocalUnram.FiniteType.matrix_gauss,
      ``GL3LLC.LocalUnram.ClassicalType.matrix_gauss ]),
    -- prop:unramified-direct-epsilon
    (1700, #[
      ``GL3LLC.LocalUnram.Compact.combine_bijective,
      ``GL3LLC.LocalUnram.Compact.uniformizer,
      ``GL3LLC.LocalUnram.Compact.project_incl,
      ``GL3LLC.LocalUnram.Compact.extend_incl,
      ``GL3LLC.LocalUnram.Compact.project_surj,
      ``GL3LLC.LocalUnram.Compact.flatten_injective,
      ``GL3LLC.LocalUnram.Compact.flatten_surjective,
      ``GL3LLC.LocalUnram.Compact.transitive,
      ``GL3LLC.LocalUnram.Compact.repCongr,
      ``GL3LLC.LocalUnram.Compact.pullCongr,
      ``GL3LLC.LocalUnram.Compact.bidual,
      ``GL3LLC.LocalUnram.Compact.of_inflated,
      ``GL3LLC.LocalUnram.Compact.of_smaller,
      ``GL3LLC.LocalUnram.Compact.torus_one,
      ``GL3LLC.LocalUnram.Compact.Jone_iff,
      ``GL3LLC.LocalUnram.Compact.strip,
      ``GL3LLC.LocalUnram.Compact.tame_unique,
      ``GL3LLC.LocalUnram.Compact.determinant_lift,
      ``GL3LLC.LocalUnram.Compact.scalar_action,
      ``GL3LLC.LocalUnram.ClassicalType.green_row,
      ``GL3LLC.LocalUnram.ClassicalType.positive_induction,
      ``GL3LLC.LocalUnram.ClassicalType.normalized_induction,
      ``GL3LLC.LocalUnram.ClassicalType.compact_induction,
      ``GL3LLC.LocalUnram.ClassicalType.normalized_model,
      ``GL3LLC.LocalUnram.Wild.principal_card,
      ``GL3LLC.LocalUnram.Wild.unit_card,
      ``GL3LLC.LocalUnram.Wild.quotient,
      ``GL3LLC.LocalUnram.Wild.tame_det,
      ``GL3LLC.LocalUnram.Wild.normalized,
      ``GL3LLC.LocalUnram.ClassicalType.det_reduction,
      ``GL3LLC.LocalUnram.ClassicalType.twist_coefficient,
      ``GL3LLC.LocalUnram.ClassicalType.twist_compact,
      ``GL3LLC.LocalUnram.Model.coefficient,
      ``GL3LLC.LocalUnram.GJ.lift_schwartz,
      ``GL3LLC.LocalUnram.GJ.fourier_scaled,
      ``GL3LLC.LocalUnram.GJ.box_volume,
      ``GL3LLC.LocalUnram.GJ.fiber_nonzero,
      ``GL3LLC.LocalUnram.GJ.sum_data,
      ``GL3LLC.LocalUnram.GJ.primal,
      ``GL3LLC.LocalUnram.GJ.dual_integral,
      ``GL3LLC.LocalUnram.ClassicalType.compact_normalized,
      ``GL3LLC.LocalUnram.ClassicalType.compact_trace,
      ``GL3LLC.LocalUnram.GJ.laurent_equation,
      ``GL3LLC.LocalUnram.functional_equation,
      ``GL3LLC.LocalUnram.first_shell,
      ``GL3LLC.LocalUnram.direct_epsilon,
      ``GL3LLC.LocalUnram.direct_standard ]),
    -- lem:cubic-quadratic-constants
    (1794, #[
      ``GL3LLC.CubicQuadraticGauss.G_eq_quadraticChar_mul,
      ``GL3LLC.CubicQuadraticGauss.G_one_sq,
      ``GL3LLC.CubicQuadraticGauss.G_div_two_cube,
      ``GL3LLC.CubicTraceImage.trace_lattice_eq,
      ``GL3LLC.StationaryLeadingTrace.character_teichmuller_uniformizer_neg_w,
      ``GL3LLC.CubicInductionConstant.langlandsConstant_table,
      ``GL3LLC.CubicInductionConstant.exists_langlandsConstant_gaussian ]),
    -- lem:cubic-stationary-sum
    (1841, #[
      ``GL3LLC.CubicTwistLinearizer.exists_coefficient,
      ``GL3LLC.CubicWildDifferent.w_pos,
      ``GL3LLC.StationaryCubicManuscript.exists_cubic_stationary_sum_manuscript ]),
    -- prop:sep-normal-form
    (1921, #[
      ``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.deep_normal_form,
      ``GL3LLC.AutomorphicCubic.central_character ]),
    -- thm:sep-deep
    (1948, #[
      ``GL3LLC.CubicComparison.deep,
      ``GL3LLC.CubicComparison.Matches,
      ``GL3LLC.CubicWeil.deep_weil_formulas,
      ``GL3LLC.CubicDeepStationary.exists_deep_central_formulas,
      ``GL3LLC.Aligned.deep ]),
    -- lem:full-Witt-quadratic-depth
    (2015, #[
      ``GL3LLC.WittDifferential.truncatedD_apply,
      ``GL3LLC.WittDifferential.truncatedD_add,
      ``GL3LLC.WittPolar.polar_decomposition,
      ``GL3LLC.WittPolar.quadratic_unit,
      ``GL3LLC.Fourier.laurentPsi_exp,
      ``GL3LLC.WittPolar.character_last,
      ``GL3LLC.ManuscriptFourier.polar_decomposition,
      ``GL3LLC.ManuscriptFourier.quadratic_unit,
      ``GL3LLC.Aligned.standard_representative ]),
    -- prop:near-embedding-full-type
    (2055, #[
      ``GL3LLC.LaurentEmbedding.Extension.matrix_ratio,
      ``GL3LLC.LaurentEmbedding.Extension.matrix_beta,
      ``GL3LLC.LaurentEmbedding.Frame.connection_residue,
      ``GL3LLC.LaurentEmbedding.Extension.adapted_change,
      ``GL3LLC.AutomorphicCubic.adapted_transfer ]),
    -- lem:Fourier-basic-properties
    (2205, #[
      ``GL3LLC.Fourier.exists_tame_uniformizer,
      ``GL3LLC.Fourier.gamma,
      ``GL3LLC.DirectCheck.Checked.Fourier.sigma,
      ``GL3LLC.Fourier.Q_geometric,
      ``GL3LLC.Fourier.gamma_swan,
      ``GL3LLC.Fourier.tame_induction,
      ``GL3LLC.Fourier.fourier_basic_properties,
      ``GL3LLC.DirectCheck.Checked.Fourier.basic_properties,
      ``GL3LLC.ManuscriptFourier.tame_induction ]),
    -- prop:critical-normalization
    (2220, #[
      ``GL3LLC.WittPolar.residual,
      ``GL3LLC.DirectCheck.Checked.LaurentEmbedding.Extension.critical_adapted,
      ``GL3LLC.DirectCheck.Checked.Fourier.critical_parameter ]),
    -- lem:Fourier-invariant-multiplicativity
    (2292, #[
      ``GL3LLC.Fourier.Invariants.D,
      ``GL3LLC.Fourier.Invariants.Phi,
      ``GL3LLC.Fourier.Invariants.E,
      ``GL3LLC.Fourier.inertiaFixed_det,
      ``GL3LLC.Fourier.Invariants.multiplicativity ]),
    -- lem:rank-one-extension-traces
    (2337, #[
      ``GL3LLC.Fourier.RayLine.asw_unique,
      ``GL3LLC.Fourier.RayLine.kummer_unique,
      ``GL3LLC.Fourier.RayLine.angular_formula,
      ``GL3LLC.Fourier.RayLine.closed_formula,
      ``GL3LLC.Fourier.RayLine.factors_exist,
      ``GL3LLC.Fourier.RayLine.identify,
      ``GL3LLC.Fourier.RayLine.symbol_signed,
      ``GL3LLC.Fourier.RayLine.signed_action,
      ``GL3LLC.Fourier.RayLine.polar_factor,
      ``GL3LLC.Fourier.RayLine.extend_mul,
      ``GL3LLC.Fourier.RayLine.eigentensor_eq,
      ``GL3LLC.Fourier.RayLine.tame_trace,
      ``GL3LLC.Fourier.RayLine.wild_trace,
      ``GL3LLC.Fourier.RayLine.tensor_germs,
      ``GL3LLC.Fourier.RayLine.tensor_point,
      ``GL3LLC.Fourier.RayLine.tensor_cycle,
      ``GL3LLC.Fourier.RayLine.extend,
      ``GL3LLC.Fourier.RayLine.germs,
      ``GL3LLC.Fourier.RayLine.pointCycle_exists,
      ``GL3LLC.Fourier.RayLine.point_trace,
      ``GL3LLC.Fourier.RayLine.principalFactor_val,
      ``GL3LLC.Fourier.RayLine.normalized_trace,
      ``GL3LLC.Fourier.cycleEquiv ]),
    -- lem:Fourier-cohomology-evaluation
    (2381, #[
      ``GL3LLC.Fourier.LinearFamily.fixed_germ,
      ``GL3LLC.Fourier.LinearFamily.cohomology_fixed,
      ``GL3LLC.Fourier.LinearFamily.Adic.at_of_finite,
      ``GL3LLC.Fourier.LinearFamily.cohomology_at,
      ``GL3LLC.Fourier.RayLine.minus_one,
      ``GL3LLC.Fourier.Stationary.linear_stalk ]),
    -- prop:unified-rank-one-bridge
    (2417, #[
      ``GL3LLC.Fourier.PolynomialStalk.linear,
      ``GL3LLC.Fourier.numerical_line,
      ``GL3LLC.Fourier.Stationary.line_identity,
      ``GL3LLC.Fourier.Stationary.uniformizer_change ]),
    -- lem:unified-polynomial-ratio
    (2475, #[
      ``GL3LLC.Fourier.PolynomialStalk.polynomial,
      ``GL3LLC.Fourier.PolynomialStalk.ratio,
      ``GL3LLC.FourierNewton.polynomial_sum,
      ``GL3LLC.FourierNewton.G_ne_zero,
      ``GL3LLC.Fourier.Stationary.linear_stalk ]),
    -- thm:unified-finite-extension-fourier
    (2547, #[
      ``GL3LLC.Fourier.Stationary.Place.rank_difference,
      ``GL3LLC.Fourier.Stationary.stationary_ratio,
      ``GL3LLC.Fourier.Stationary.polynomial_fourier,
      ``GL3LLC.Fourier.Stationary.formal_fourier ]),
    -- lem:Fourier-induction-compatibility
    (2607, #[
      ``GL3LLC.Fourier.Stationary.total_compatibility,
      ``GL3LLC.Fourier.Stationary.Residue.compatibility,
      ``GL3LLC.Fourier.Stationary.induction_compatibility ]),
    -- thm:unified-cubic-epsilon-bridge
    (2661, #[
      ``GL3LLC.Fourier.Stationary.finite_identity,
      ``GL3LLC.Fourier.Stationary.determinant_epsilon,
      ``GL3LLC.DirectCheck.Checked.Fourier.determinant_epsilon ]),
    -- lem:unified-affine-detection
    (2681, #[
      ``GL3LLC.AffineEtale.Local.detect,
      ``GL3LLC.DirectCheck.Checked.AffineEtale.reductions_detect ]),
    -- lem:tame-symbol-line
    (2775, #[
      ``GL3LLC.Fourier.RelativeSection.signed_base,
      ``GL3LLC.Fourier.RelativeSection.tame_independent,
      ``GL3LLC.Fourier.RelativeSection.tame_symbol,
      ``GL3LLC.Fourier.RelativeSection.tame_adic,
      ``GL3LLC.DirectCheck.Checked.Fourier.RelativeBasis.tame_section,
      ``GL3LLC.Fourier.symbol_norm,
      ``GL3LLC.DirectCheck.Checked.Fourier.Geometry.DetLine.symbol,
      ``GL3LLC.DirectCheck.Checked.Fourier.RelativeBasis.compatible_evaluation ]),
    -- lem:character-evaluation-family
    (2786, #[
      ``GL3LLC.Fourier.RelativeSection.trait_action,
      ``GL3LLC.Fourier.RelativeSection.unit_of_constant_order,
      ``GL3LLC.Fourier.RelativeSection.evaluation_family,
      ``GL3LLC.Fourier.RelativeSection.evaluation_constants,
      ``GL3LLC.Fourier.RelativeSection.evaluation_adic,
      ``GL3LLC.Fourier.RelativeSection.ev_mul,
      ``GL3LLC.Fourier.RelativeSection.ev_jet,
      ``GL3LLC.DirectCheck.Checked.Fourier.RelativeBasis.evaluation_hom,
      ``GL3LLC.DirectCheck.Checked.Fourier.RelativeBasis.compatible_evaluation,
      ``GL3LLC.DirectCheck.Checked.Fourier.RelativeBasis.evaluate_weil,
      ``GL3LLC.Fourier.RelativeBasis.value_jet ]),
    -- prop:cubic-deformation
    (2829, #[
      ``GL3LLC.DirectCheck.Checked.Fourier.exists_deformation,
      ``GL3LLC.Fourier.Deformation.open_nonempty,
      ``GL3LLC.WittPolar.relative_residual,
      ``GL3LLC.WittPolar.deformed_characters,
      ``GL3LLC.LaurentEmbedding.Extension.deformed_type,
      ``GL3LLC.LaurentEmbedding.Extension.deformed_type_zero,
      ``GL3LLC.Fourier.deformed_induction_all_lengths,
      ``GL3LLC.Fourier.stationaryLine_eq ]),
    -- prop:Fourier-determinant-families
    (2908, #[
      ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.chart_spec,
      ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.chart_comp,
      ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.scheme_change,
      ``GL3LLC.Fourier.Geometry.Adic.hasFrames,
      ``GL3LLC.Fourier.Geometry.Adic.proposition_11_5_torsors,
      ``GL3LLC.Fourier.Geometry.Adic.proposition_11_5_geometric,
      ``GL3LLC.Fourier.Geometry.Adic.geometric_generic,
      ``GL3LLC.Fourier.Geometry.Adic.Geometric.swan_bound,
      ``GL3LLC.Fourier.Geometry.Adic.Change.restrict_comp,
      ``GL3LLC.Fourier.Geometry.Adic.Change.pull_comp,
      ``GL3LLC.Fourier.Geometry.Adic.Change.pulledFibre_eq,
      ``GL3LLC.Fourier.Geometry.Adic.Change.pull_quotient,
      ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.reduction_pull,
      ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.reduction_change,
      ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.reduction_lc,
      ``GL3LLC.Fourier.Geometry.Adic.Change.universal,
      ``GL3LLC.Fourier.constant_family,
      ``GL3LLC.DirectCheck.Checked.Fourier.Geometry.determinant_families,
      ``GL3LLC.DirectCheck.Checked.Fourier.Geometry.first_stationary,
      ``GL3LLC.DirectCheck.Checked.Fourier.Geometry.second_family,
      ``GL3LLC.DirectCheck.Checked.Fourier.Geometry.second_output_spec,
      ``GL3LLC.Fourier.Geometry.reduce_preserves_swan,
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.first_relative,
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.second_relative,
      ``GL3LLC.Fourier.Geometry.Adic.comparison_exists,
      ``GL3LLC.Fourier.Geometry.Adic.CoefficientStalk.free_and_change,
      ``GL3LLC.DirectCheck.Checked.Fourier.Geometry.Adic.proposition_11_5 ]),
    -- thm:unified-large-conductor-comparison
    (3002, #[
      ``GL3LLC.DirectCheck.Checked.ManuscriptFourier.unified_large_conductor_comparison,
      ``GL3LLC.DirectCheck.Checked.Fourier.Deformation.match_by_evaluation,
      ``GL3LLC.DirectCheck.Checked.Fourier.Deformation.match_of_reductions,
      ``GL3LLC.DirectCheck.Checked.Fourier.automorphic_family,
      ``GL3LLC.Fourier.gauss_family,
      ``GL3LLC.DirectCheck.Checked.ManuscriptFourier.determinant_evaluation,
      ``GL3LLC.DirectCheck.Checked.ManuscriptFourier.specialize_deformation ]),
    -- lem:Fourier-component-maps
    (3063, #[
      ``GL3LLC.Fourier.Component.Henselian.maps,
      ``GL3LLC.Fourier.Component.Henselian.cross,
      ``GL3LLC.Fourier.Component.Henselian.polynomial_maps,
      ``GL3LLC.Fourier.Component.Henselian.quadratic_quartic,
      ``GL3LLC.Fourier.Component.Henselian.disjoint_sum,
      ``GL3LLC.Fourier.Component.open_composite,
      ``GL3LLC.Fourier.Component.open_disjoint,
      ``GL3LLC.Fourier.Component.composite,
      ``GL3LLC.Fourier.Component.affine_clean,
      ``GL3LLC.Fourier.Component.affine_dimension,
      ``GL3LLC.Fourier.Component.split_family ]),
    -- prop:quartic-component-comparison
    (3084, #[
      ``GL3LLC.Fourier.Quartic.polar_expansion,
      ``GL3LLC.Fourier.Quartic.Profile.finite_chart_centered,
      ``GL3LLC.Fourier.quartic_component_maps_centered,
      ``GL3LLC.Fourier.quartic_component_maps,
      ``GL3LLC.Fourier.Quartic.centering,
      ``GL3LLC.Fourier.Quartic.center_order,
      ``GL3LLC.Fourier.Quartic.scale_order,
      ``GL3LLC.Fourier.Quartic.OnSource.blowup_source ]),
    -- lem:component-equivariance
    (3154, #[
      ``GL3LLC.Fourier.Component.Henselian.descend,
      ``GL3LLC.Fourier.Component.Henselian.Realization.intertwines,
      ``GL3LLC.Fourier.Component.Henselian.Realization.induced_intertwines,
      ``GL3LLC.Fourier.Component.Henselian.Realization.equivariance,
      ``GL3LLC.Fourier.Component.equivariant,
      ``GL3LLC.Fourier.Component.intertwining,
      ``GL3LLC.DirectCheck.Checked.Fourier.Component.comparison ]),
    -- prop:conceptual-tame-compatibility
    (3184, #[
      ``GL3LLC.Fourier.exists_tame_adapted,
      ``GL3LLC.Fourier.TamePower.exists_square,
      ``GL3LLC.Fourier.TamePower.gamma_pull,
      ``GL3LLC.DirectCheck.Checked.Fourier.tame_compatibility,
      ``GL3LLC.Fourier.normalized_tame_cover ]),
    -- lem:odd-closure-induction-constant
    (3281, #[
      ``GL3LLC.CubicInductionConstant.odd_closure,
      ``GL3LLC.OddGroupDual.not_equiv_dual,
      ``GL3LLC.OddGroupPairs.eval_perm ]),
    -- lem:matrix-factor-tame-transfer
    (3303, #[
      ``GL3LLC.DirectCheck.Checked.Fourier.matrix_transfer,
      ``GL3LLC.Fourier.TamePower.trace_psi,
      ``GL3LLC.Fourier.TamePower.norm_parameter ]),
    -- thm:equal-characteristic-comparison
    (3317, #[
      ``GL3LLC.DirectCheck.Checked.Fourier.Aligned.equal_characteristic_comparison,
      ``GL3LLC.Fourier.tame_descent,
      ``GL3LLC.Fourier.TamePower.exists_odd_galois,
      ``GL3LLC.Fourier.TamePower.odd_closure_thirteen,
      ``GL3LLC.CubicInductionConstant.odd_closure,
      ``GL3LLC.DirectCheck.Checked.ManuscriptProof.Fourier.realizes_exists,
      ``GL3LLC.DirectCheck.Checked.ManuscriptProof.Fourier.coordinate_comparison,
      ``GL3LLC.Fourier.TamePower.Manuscript.splitting_degree_dvd,
      ``GL3LLC.DirectCheck.Checked.Fourier.ManuscriptDescent.tame_descent ]),
    -- thm:mixed-strict
    (3380, #[
      ``GL3LLC.DirectCheck.Checked.CubicParameter.mixed_strict,
      ``GL3LLC.CubicParameter.ChosenCorrection,
      ``GL3LLC.CubicComparison.Matches ]),
    -- lem:cubic-different-norm
    (3392, #[
      ``GL3LLC.CubicDifferent.cubic_different_norm_depth ]),
    -- lem:correction-character-properties
    (3402, #[
      ``GL3LLC.CubicParameter.exists_corrector_weak,
      ``GL3LLC.StrictCubicKappa.exists_uniform_correction,
      ``GL3LLC.StrictCubicKappa.Canonical,
      ``GL3LLC.StrictCubicKappa.Canonical.unique,
      ``GL3LLC.CorrectionJets.teichScaledCoefficient_three_unique,
      ``GL3LLC.CubicParameter.correction_jet_zero,
      ``GL3LLC.StationaryCanonicalCharacterNormalization.canonicalBaseJetAtRadius_zero_eq_one,
      ``GL3LLC.CubicParameter.correction_top_value,
      ``GL3LLC.CubicParameter.correction_conductor,
      ``GL3LLC.CubicParameter.correction_normalizations,
      ``GL3LLC.CubicParameter.correction_base_unit ]),
    -- lem:formal-cubic-residue
    (3462, #[
      ``GL3LLC.FormalResidue.formal_cubic_residue ]),
    -- lem:normalized-cubic-stationary
    (3498, #[
      ``GL3LLC.StationaryNormalizedCubicKappa.exists_normalized_cubic_stationary_phase_eq_actual_kappa,
      ``GL3LLC.StationaryZeroCoefficient.zero_coefficient_stationary_identity,
      ``GL3LLC.CubicParameter.boundary_stationary_phase ]),
    -- lem:strict-kappa-stability
    (3561, #[
      ``GL3LLC.CubicParameter.correction_stability_of_normalizes,
      ``GL3LLC.CubicParameter.correction_stability,
      ``GL3LLC.StrictLayerTransfer.transfer_sum,
      ``GL3LLC.CubicParameter.corrector_agreement ]),
    -- lem:strict-normalization
    (3610, #[
      ``GL3LLC.CubicParameter.corrected_normal_form,
      ``GL3LLC.CubicParameter.strict_normal_form,
      ``GL3LLC.CubicParameter.model_scalar_action ]),
    -- lem:minimal-cubic-derivative
    (3669, #[
      ``GL3LLC.MinimalCubicDerivative.ord_derivative,
      ``GL3LLC.ManuscriptMixed.scaled_discriminant,
      ``GL3LLC.Aligned.ord_derivative ]),
    -- prop:mixed-depressed
    (3679, #[
      ``GL3LLC.CubicParameter.mixed_depressed,
      ``GL3LLC.CubicParameter.pure_companion_not_adapted,
      ``GL3LLC.ManuscriptMixed.pure_companion_obstruction,
      ``GL3LLC.ManuscriptMixed.pure_trial,
      ``GL3LLC.ManuscriptMixed.mixed_depressed ]),
    -- thm:mixed-boundary
    (3741, #[
      ``GL3LLC.DirectCheck.Checked.CubicParameter.mixed_boundary,
      ``GL3LLC.CubicParameter.boundary_weil_formulas,
      ``GL3LLC.CubicParameter.boundary_stationary_cancel,
      ``GL3LLC.LocalWeil.permuted_of_induced ]),
    -- lem:boundary-field-correction
    (3769, #[
      ``GL3LLC.CubicParameter.companion_unique,
      ``GL3LLC.CubicParameter.companion_properties,
      ``GL3LLC.CubicParameter.old_normalization,
      ``GL3LLC.CubicParameter.boundary_prescribed,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.boundary_original_conductor,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.boundary_parameter,
      ``GL3LLC.CubicParameter.normalize_change,
      ``GL3LLC.CubicParameter.boundary_derivative_residue,
      ``GL3LLC.CubicParameter.boundary_ratio_derivative,
      ``GL3LLC.CubicParameter.correction_top_value,
      ``GL3LLC.CubicParameter.boundary_norm_correction_value,
      ``GL3LLC.StrictBetaNormalization.principal_root,
      ``GL3LLC.Fourier.principal_pow_bijective ]),
    -- lem:boundary-initial-character
    (3825, #[
      ``GL3LLC.CubicParameter.boundary_initial_at,
      ``GL3LLC.CubicParameter.boundary_witness,
      ``GL3LLC.CubicParameter.InitialValues,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.boundary_initial_character,
      ``GL3LLC.CubicParameter.BoundaryInduction,
      ``GL3LLC.CubicParameter.corrected_not_adapted,
      ``GL3LLC.BoundaryConstruction.boundaryQuartic_normalized_root,
      ``GL3LLC.BoundaryQuarticResidues.ratio,
      ``GL3LLC.BoundaryQuarticResidues.difference,
      ``GL3LLC.CubicParameter.boundary_cube_character ]),
    -- prop:boundary-normalized-character
    (3902, #[
      ``GL3LLC.DirectCheck.Checked.CubicParameter.boundary_normalized_character,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.boundary_descent,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.boundary_different_stability,
      ``GL3LLC.CubicParameter.second_difference,
      ``GL3LLC.CubicParameter.boundary_norm_scalar,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.normalized_lift ]),
    -- lem:boundary-full-character
    (4010, #[
      ``GL3LLC.CubicParameter.boundary_full_character ]),
    -- lem:cyclic-equality-high
    (4096, #[
      ``GL3LLC.LocalWeil.cyclic_equality_high,
      ``GL3LLC.LocalWeil.high_twist_descent,
      ``GL3LLC.LocalWeil.restriction_square,
      ``GL3LLC.CubicParameter.high_automorphic_at,
      ``GL3LLC.CubicParameter.high_automorphic ]),
    -- lem:cyclic-equality-character
    (4173, #[
      ``GL3LLC.CyclicCubicQuotient.second_unramified,
      ``GL3LLC.CyclicCubicQuotient.second_uniformizer,
      ``GL3LLC.CyclicCubicQuotient.quotient_conductor,
      ``GL3LLC.CyclicCubicQuotient.quotient_cube,
      ``GL3LLC.LocalWeil.cyclic_nine ]),
    -- prop:boundary-quartic-frobenius
    (4210, #[
      ``GL3LLC.BoundaryQuarticFrobenius.factorization,
      ``GL3LLC.BoundaryArtinSchreier.rootEquiv,
      ``GL3LLC.CubicParameter.cyclic_second_phase,
      ``GL3LLC.CubicParameter.boundary_quartic_frobenius,
      ``GL3LLC.ManuscriptMixed.Quartic.frobenius_permutation,
      ``GL3LLC.ManuscriptMixed.Quartic.factorization,
      ``GL3LLC.ManuscriptMixed.boundary_quartic_frobenius ]),
    -- prop:source-self-twist-bound
    (4261, #[
      ``GL3LLC.DirectCheck.Checked.CubicParameter.source_self_twist_bound,
      ``GL3LLC.CubicParameter.self_twist_unit_identity,
      ``GL3LLC.CubicParameter.self_twist_exact,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.self_twist_leading,
      ``GL3LLC.CubicParameter.depressed_norm_quadratic ]),
    -- lem:boundary-tame-splitting
    (4359, #[
      ``GL3LLC.BoundaryOctic.boundary_tame_splitting,
      ``GL3LLC.BoundaryOcticPlane.projective,
      ``GL3LLC.BoundaryOcticPlane.base_projective,
      ``GL3LLC.BoundaryOcticPlane.planeAction_injective,
      ``GL3LLC.BoundaryOcticPairing.planeAction_det ]),
    -- lem:boundary-norm-pullback
    (4409, #[
      ``GL3LLC.BoundaryCompositum.exists_compositum,
      ``GL3LLC.CubicParameter.boundary_norm_pullback,
      ``GL3LLC.BoundaryTraceResidue.trace_character,
      ``GL3LLC.BoundaryTraceNormalization.exists_normalized,
      ``GL3LLC.TameHighNorm.coefficient_bound,
      ``GL3LLC.BoundaryPrimedQuartic.primed_ratio,
      ``GL3LLC.CubicParameter.scale_match ]),
    -- prop:tame-base-self-twists
    (4450, #[
      ``GL3LLC.BoundaryTameBase.normalized_primed_root,
      ``GL3LLC.BoundaryTameBase.cyclic_twists_at,
      ``GL3LLC.BoundaryTameBase.TameConclusion,
      ``GL3LLC.CubicParameter.NormalizedAtRoot,
      ``GL3LLC.CubicParameter.normalized_at_root,
      ``GL3LLC.CubicParameter.cyclic_at_root,
      ``GL3LLC.CubicParameter.tame_witness,
      ``GL3LLC.DirectCheck.Checked.BoundaryTameBase.cyclic_twists,
      ``GL3LLC.BoundaryPrimedQuartic.primed_root_square,
      ``GL3LLC.BoundaryPrimedQuartic.primed_splits,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.matched_twist_digits,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.cyclic_match,
      ``GL3LLC.CubicParameter.boundary_galois,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.boundary_extension,
      ``GL3LLC.BoundaryProjectiveTwist.leading_form ]),
    -- lem:linear-Galois-invariance
    (4523, #[
      ``GL3LLC.BoundaryTameBase.linear_invariance,
      ``GL3LLC.BoundaryTameBase.automorphic_invariant,
      ``GL3LLC.SelfTwist.exists_projective_twist,
      ``GL3LLC.BoundaryProjectiveTwist.pairing_invariant,
      ``GL3LLC.CubicComparison.projective_rigidity,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.boundary_extension,
      ``GL3LLC.LocalWeil.tame_extension_swan ]),
    -- thm:boundary-tame-descent
    (4563, #[
      ``GL3LLC.DirectCheck.Checked.CubicParameter.tame_descent,
      ``GL3LLC.CubicParameter.norm_descent,
      ``GL3LLC.CubicParameter.primary_ratio,
      ``GL3LLC.TameQuadraticPullback.linearizes,
      ``GL3LLC.LocalWeil.restriction_fourth,
      ``GL3LLC.CubicParameter.match_class,
      ``GL3LLC.LocalWeil.descend_class ]),
    -- rem:boundary-primitivity
    (4642, #[
      ``GL3LLC.DirectCheck.Checked.BoundaryPrimitive.primitive,
      ``GL3LLC.BoundaryOcticPlane.base_projective,
      ``GL3LLC.SelfTwist.invariant_line_of_permuted,
      ``GL3LLC.BoundaryNoStableLine.plane_no_stable_line,
      ``GL3LLC.LocalWeil.permuted_of_induced,
      ``GL3LLC.ManuscriptMixed.diagonal_decomposition,
      ``GL3LLC.ManuscriptMixed.no_stable_line,
      ``GL3LLC.ManuscriptMixed.primitive ]),
    -- thm:mixed-all-minimal
    (4658, #[
      ``GL3LLC.DirectCheck.Checked.CubicParameter.mixed_reduction,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.mixed_matching,
      ``GL3LLC.DirectCheck.Checked.CubicParameter.mixed_all_minimal ]),
    -- rem:mixed-equal-close-fields
    (4671, #[
      ``GL3LLC.CloseFields.fourier_of_match,
      ``GL3LLC.CloseFields.local_small_conductor_comparison_with_fourier,
      ``GL3LLC.CloseFields.local_small_conductor_comparison_of_quotient,
      ``GL3LLC.CloseFields.Proximity.inverse_match,
      ``GL3LLC.DirectCheck.Checked.RankThree.Direct.equal_supercuspidal_fourier ]),
    -- thm:supercuspidal-correspondence
    (4680, #[
      ``GL3LLC.RankThree.Direct.supercuspidal,
      ``GL3LLC.DirectCheck.Checked.RankThree.Direct.equal_supercuspidal_fourier,
      ``GL3LLC.RankThree.match_of_bounded_twists,
      ``GL3LLC.RankThree.Direct.correspondence_of_counts,
      ``GL3LLC.DirectCheck.Checked.ManuscriptProof.RankThree.Correspondence.equal_image,
      ``GL3LLC.DirectCheck.Checked.ManuscriptProof.RankThree.Correspondence.equal_untwist,
      ``GL3LLC.RankThree.Correspondence.mixed_minimal,
      ``GL3LLC.RankThree.Correspondence.mixed_untwist,
      ``GL3LLC.RankThree.Direct.unramified_image,
      ``GL3LLC.RankThree.Direct.pair_image,
      ``GL3LLC.RankThree.Correspondence.cubic_independent,
      ``GL3LLC.RankThree.Correspondence.untwist_independent,
      ``GL3LLC.DirectCheck.Checked.RankThree.Direct.mixed_local ]),
    -- lem:Iwahori-fixed-conductor
    (4708, #[
      ``GL3LLC.GeneralIwahori.functional_equation,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.GeneralIwahori.fixed_bound,
      ``GL3LLC.GeneralIwahori.shift_unit,
      ``GL3LLC.GeneralIwahori.phase_equality ]),
    -- prop:automorphic-normalized-count
    (4745, #[
      ``GL3LLC.IwahoriNormalizer.regularEquiv,
      ``GL3LLC.IwahoriNormalizer.regularInduction_iff,
      ``GL3LLC.IwahoriNormalizer.regular_mem_K,
      ``GL3LLC.IwahoriNormalizer.regular_dimension,
      ``GL3LLC.IwahoriNormalizer.automorphic_normalized_count,
      ``GL3LLC.IwahoriNormalizer.Manuscript.trace_intersection,
      ``GL3LLC.IwahoriNormalizer.Manuscript.newton_irreducible,
      ``GL3LLC.IwahoriNormalizer.Fractional.fractional_ideals,
      ``GL3LLC.IwahoriNormalizer.Manuscript.regular_common,
      ``GL3LLC.DirectCheck.Checked.IwahoriNormalizer.Manuscript.regularEquiv,
      ``GL3LLC.DirectCheck.Checked.IwahoriNormalizer.Manuscript.automorphic_normalized_count ]),
    -- prop:Weil-normalized-count
    (4792, #[
      ``GL3LLC.RankThree.LocalCount.count,
      ``GL3LLC.RankThree.LocalCount.mixed,
      ``GL3LLC.DirectCheck.Checked.Fourier.fourier_normalized_count ]),
    -- prop:prime-Swan-correspondence
    (4867, #[
      ``GL3LLC.RankThree.prime_correspondence,
      ``GL3LLC.RankThree.Direct.swan_slice_correspondence ]),
    -- lem:automorphic-conductor-lowering
    (4875, #[
      ``GL3LLC.Section17AutomorphicLoweringActual.exists_prime_to_three_swan_twist,
      ``GL3LLC.RankThree.AutoClass.lower,
      ``GL3LLC.RankThree.Correspondence.lower ]),
    -- lem:Weil-conductor-lowering
    (4886, #[
      ``GL3LLC.LocalWeil.wild_rank_one,
      ``GL3LLC.LocalWeil.wild_lowering,
      ``GL3LLC.LocalWeil.weil_conductor_lowering,
      ``GL3LLC.RankThree.WeilClass.lower ]),
    -- lem:WD-block-decomposition
    (4971, #[
      ``GL3LLC.Full.GeneralBlocks.Manuscript.centered_blocks,
      ``GL3LLC.Full.GeneralBlocks.Realizes.dim,
      ``GL3LLC.Full.chains_equiv_of_rank_eq,
      ``GL3LLC.Full.block_theorem,
      ``GL3LLC.Full.blocks_spec,
      ``GL3LLC.Full.GeneralBlocks.Homogeneous.twist_free,
      ``GL3LLC.Full.GeneralBlocks.Homogeneous.homogeneous_chains,
      ``GL3LLC.Full.GeneralBlocks.Manuscript.four_ranks,
      ``GL3LLC.Full.GeneralBlocks.Manuscript.unique_isomorphic,
      ``GL3LLC.Full.GeneralBlocks.Manuscript.dimension_formula ]),
    -- prop:small-rank-inputs
    (5007, #[
      ``GL3LLC.Full.rank_one_reciprocity,
      ``GL3LLC.PureLocal.Full.segmentMap,
      ``GL3LLC.PureLocal.Full.segmentMap_eps,
      ``GL3LLC.PureLocal.Full.segmentMap_standardL,
      ``GL3LLC.RankTwo.twisted_factors,
      ``GL3LLC.PureLocal.Full.ll₃_spec,
      ``GL3LLC.PureLocal.Full.ll₃_match,
      ``GL3LLC.PureLocal.Full.ll₃_twist,
      ``GL3LLC.PureLocal.Full.ll₃_scalar,
      ``GL3LLC.RankThree.Correspondence.twisted_factors,
      ``GL3LLC.Dyadic.hasse_eighth,
      ``GL3LLC.Dyadic.root ]),
    -- prop:Langlands-quotients
    (5085, #[
      ``GL3LLC.Full.General.classification,
      ``GL3LLC.Full.General.independent,
      ``GL3LLC.Full.General.exponent_unique,
      ``GL3LLC.Full.classification,
      ``GL3LLC.Full.quotient_iff,
      ``GL3LLC.Full.quotient_unique,
      ``GL3LLC.Full.J ]),
    -- thm:full-GL3-correspondence
    (5099, #[
      ``GL3LLC.PureLocal.Full.full_GL3_correspondence,
      ``GL3LLC.PureLocal.Full.prescribed_iff,
      ``GL3LLC.PureLocal.Full.LL_twisted_factors,
      ``GL3LLC.Full.Parameter.standardL,
      ``GL3LLC.Full.Parameter.eps,
      ``GL3LLC.PureLocal.Full.LL_twist,
      ``GL3LLC.PureLocal.Full.LL_scalar,
      ``GL3LLC.PureLocal.Full.LL_supercuspidal_iff ]),
    -- Nonsupercuspidal parameters in dimension three
    (5149, #[
      ``GL3LLC.PureLocal.Full.LL_nonsupercuspidal,
      ``GL3LLC.PureLocal.Full.determinant_and_steinberg ]),
    -- prop:small-rank-standard-factors
    (5162, #[
      ``GL3LLC.Full.General.Factors.rank_two,
      ``GL3LLC.Full.General.Factors.rank_three,
      ``GL3LLC.Full.LocalStandard.cartan_volume,
      ``GL3LLC.Full.LocalStandard.determinant,
      ``GL3LLC.Full.LocalStandard.quotient_pole,
      ``GL3LLC.Full.LocalStandard.steinberg,
      ``GL3LLC.Full.LocalStandard.jacquet,
      ``GL3LLC.Full.LocalStandard.J_factors,
      ``GL3LLC.Full.LocalStandard.J_common_twist,
      ``GL3LLC.Full.LocalStandard.Two.twisted_factors ]),
    -- lem:close-fields-Weil-transport
    (5514, #[
      ``GL3LLC.CloseFields.Proximity.moduleIso_unique,
      ``GL3LLC.CloseFields.Proximity.exists_compatibleAdd,
      ``GL3LLC.CloseFields.Proximity.transport_character,
      ``GL3LLC.CloseFields.Proximity.exists_transport_of_quotient,
      ``GL3LLC.CloseFields.Proximity.exists_graph_transport,
      ``GL3LLC.CloseFields.Proximity.Transport.local_factors,
      ``GL3LLC.CloseFields.WeilTransport.all_ranks,
      ``GL3LLC.CloseFields.WeilTransport.Paired.unique,
      ``GL3LLC.CloseFields.WeilTransport.Paired.invariants,
      ``GL3LLC.CloseFields.Proximity.rank_one_epsilon ]),
    -- lem:finite-automorphic-transport
    (5612, #[
      ``GL3LLC.CloseFields.Proximity.RegularWeight.induces,
      ``GL3LLC.CloseFields.Proximity.RegularTypeClass.induction_iff,
      ``GL3LLC.CloseFields.Proximity.RegularTypeClass.inductionEquiv,
      ``GL3LLC.CloseFields.Proximity.regular_type_bijection,
      ``GL3LLC.CloseFields.Proximity.regular_type_transport,
      ``GL3LLC.CloseFields.Proximity.central_value_bijection,
      ``GL3LLC.CloseFields.Proximity.RegularTypeClass.induction_scalar_iff,
      ``GL3LLC.CloseFields.Proximity.RegularTypeClass.central_count,
      ``GL3LLC.CloseFields.Proximity.identified_iff_push,
      ``GL3LLC.CloseFields.Proximity.regularClassEquiv,
      ``GL3LLC.CloseFields.Proximity.finite_type_transport,
      ``GL3LLC.CloseFields.Proximity.induction_epsilon,
      ``GL3LLC.CloseFields.Proximity.TypeTransfer.factors,
      ``GL3LLC.CloseFields.Proximity.paired_induction_bijection ]),
    -- prop:close-fields-comparison
    (5670, #[
      ``GL3LLC.CloseFields.Proximity.TypeTransfer.match_iff_paired,
      ``GL3LLC.CloseFields.Proximity.TypeTransfer.inverse_is_paired,
      ``GL3LLC.CloseFields.local_small_conductor_comparison_on_graph,
      ``GL3LLC.CloseFields.local_small_conductor_comparison_with_fourier,
      ``GL3LLC.CloseFields.sharp_bounds,
      ``GL3LLC.CloseFields.Proximity.TypeTransfer.comparison,
      ``GL3LLC.CloseFields.Proximity.inverse_match,
      ``GL3LLC.CloseFields.local_small_conductor_comparison_of_quotient ])]
  let foundations := [``propext, ``Classical.choice, ``Quot.sound]
  -- Cited declarations inherited from the earlier manuscript audits.
  let earlier : List Name := [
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
    ``GL3LLC.ClassicalIntertwining.vector_compact_induction,
    ``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter,
    ``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition,
    ``GL3LLC.CloseFields.WeilTransport.deligne_quotient,
    ``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
    ``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic,
    ``GL3LLC.CubicParameter.ClassicalAdjustment.same_set,
    ``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy,
    ``GL3LLC.CubicParameter.ClassicalAdjustment.vary,
    ``GL3LLC.DeligneHenniart.congruence_irreducible,
    ``GL3LLC.DeligneHenniart.irreducible_line,
    ``GL3LLC.DeligneHenniart.permutation_line,
    ``GL3LLC.DeligneHenniart.tame_tensor,
    ``GL3LLC.DeligneHenniart.variation_line,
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
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.Hc,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.above_curve,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.perfect,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.sections,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.support,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.top,
    ``GL3LLC.Fourier.Geometry.CoefficientStalk.stable_lattice,
    ``GL3LLC.Fourier.Invariants.Classical.constant_twist,
    ``GL3LLC.Fourier.Invariants.Classical.exact_stalk,
    ``GL3LLC.Fourier.Invariants.Classical.rank,
    ``GL3LLC.Fourier.Invariants.epsilon_exact,
    ``GL3LLC.Fourier.Laumon.cycles,
    ``GL3LLC.Fourier.Laumon.cycles_equivalence,
    ``GL3LLC.Fourier.Laumon.cycles_monodromy,
    ``GL3LLC.Fourier.Laumon.cycles_rank_zero,
    ``GL3LLC.Fourier.Laumon.geometric_equivalence,
    ``GL3LLC.Fourier.Laumon.inverseCycles,
    ``GL3LLC.Fourier.Laumon.inverse_equivalence,
    ``GL3LLC.Fourier.Laumon.inverse_monodromy,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak_eq,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.compact,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.euler,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.gos,
    ``GL3LLC.Fourier.PolynomialStalk.Classical.vanish,
    ``GL3LLC.Fourier.RelativeBasis.Classical.generic_rank,
    ``GL3LLC.Fourier.RelativeBasis.Classical.purity,
    ``GL3LLC.Fourier.RelativeBasis.Classical.trait,
    ``GL3LLC.Fourier.Stationary.Geometric.branch,
    ``GL3LLC.Fourier.Stationary.Geometric.descent,
    ``GL3LLC.Fourier.Stationary.Geometric.generic,
    ``GL3LLC.Fourier.Stationary.Geometric.localization,
    ``GL3LLC.Fourier.Stationary.Geometric.stationary,
    ``GL3LLC.Fourier.Stationary.Residue.cycles_orbit,
    ``GL3LLC.Fourier.Stationary.Residue.epsilon_zero,
    ``GL3LLC.Fourier.Stationary.Residue.fixed_orbit,
    ``GL3LLC.Fourier.Stationary.Residue.push,
    ``GL3LLC.Fourier.Stationary.Tower.coordinates,
    ``GL3LLC.Fourier.Stationary.Tower.transitivity,
    ``GL3LLC.Fourier.Stationary.brauer_zero,
    ``GL3LLC.Fourier.abbes_saito,
    ``GL3LLC.Fourier.bh_induction,
    ``GL3LLC.Fourier.bh_iso,
    ``GL3LLC.Fourier.bh_surjective,
    ``GL3LLC.Fourier.hasseDavenportLift,
    ``GL3LLC.Full.IrrClass.admissible,
    ``GL3LLC.Full.IrrClass.standardEpsilon,
    ``GL3LLC.Full.IrrClass.standardL,
    ``GL3LLC.Full.artin_lines,
    ``GL3LLC.Full.artin_sum,
    ``GL3LLC.Full.block_theorem,
    ``GL3LLC.Full.classification,
    ``GL3LLC.Full.principal_duality,
    ``GL3LLC.GeneralIwahori.conductor,
    ``GL3LLC.GeneralIwahori.functional_equation,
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
    ``GL3LLC.ManuscriptLocalAudit.DH81.artin_lower,
    ``GL3LLC.ManuscriptLocalAudit.DH81.line,
    ``GL3LLC.ManuscriptLocalAudit.DH81.variation,
    ``GL3LLC.ManuscriptLocalAudit.inverse_formula,
    ``GL3LLC.RankThree.Auto.central_scale,
    ``GL3LLC.RankThree.AutoClass.standardL,
    ``GL3LLC.RankThree.AutoClass.standardL_eq_one,
    ``GL3LLC.RankThree.BH.induction_irreducible,
    ``GL3LLC.RankThree.BH.induction_parametrization,
    ``GL3LLC.RankThree.BH.naive,
    ``GL3LLC.RankThree.BH.naive_scalar,
    ``GL3LLC.RankTwo.AutoClass.standardEpsilon,
    ``GL3LLC.RankTwo.AutoClass.standardL,
    ``GL3LLC.RankTwo.bushnell_henniart,
    ``GL3LLC.Section17ClassicalDepth.depth,
    ``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed,
    ``GL3LLC.Section17ClassicalDepth.swanConductor,
    ``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth,
    ``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
    ``GL3LLC.WittPolar.artinSchreierWitt,
    ``GL3LLC.WittPolar.explicit_residue,
    ``GL3LLC.WittPolar.ghost_residue,
    ``GL3LLC.teichmuller_add_error_mem_lattice_three,
    ``GL3LLC.truncated_teichmuller_uniformizer_equiv_three,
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
  -- Additional declarations for the local version, grouped by namespace.
  let localInputs : List Name := [
    ``GL3LLC.Fourier.Component.Henselian.affineCoordinates,
    ``GL3LLC.Fourier.Component.Henselian.baseChange,
    ``GL3LLC.Fourier.Component.Henselian.diskOperations,
    ``GL3LLC.Fourier.Component.Henselian.diskSite,
    ``GL3LLC.Fourier.Component.Henselian.empty,
    ``GL3LLC.Fourier.Component.Henselian.etale,
    ``GL3LLC.Fourier.Geometry.Adic.ClassicalInput.swan_open,
    ``GL3LLC.Fourier.LinearFamily.Classical.finite_transform,
    ``GL3LLC.Fourier.LinearFamily.Classical.projection,
    ``GL3LLC.Fourier.RayLine.polar_reciprocity,
    ``GL3LLC.Fourier.RayLine.tame_reciprocity,
    ``GL3LLC.Fourier.RelativeSection.ClassicalInput.finite_reciprocity,
    ``GL3LLC.Fourier.RelativeSection.ClassicalInput.formal_parameter,
    ``GL3LLC.Fourier.RelativeSection.ClassicalInput.monodromy,
    ``GL3LLC.Fourier.RelativeSection.ClassicalInput.monodromy_change,
    ``GL3LLC.Fourier.RelativeSection.ClassicalInput.monodromy_pull,
    ``GL3LLC.Full.General.ClassicalInput.adjacent,
    ``GL3LLC.Full.General.ClassicalInput.quotient,
    ``GL3LLC.Full.General.ClassicalInput.support,
    ``GL3LLC.Full.General.Factors.principal,
    ``GL3LLC.Full.General.Proper.bz_disjoint,
    ``GL3LLC.Full.General.Proper.bz_unit,
    ``GL3LLC.LocalTypes.ClassicalInput.conductor,
    ``GL3LLC.LocalTypes.ClassicalInput.conjugacy,
    ``GL3LLC.LocalTypes.ClassicalInput.decomposition,
    ``GL3LLC.LocalTypes.ClassicalInput.depthZero,
    ``GL3LLC.LocalTypes.ClassicalInput.exhaust,
    ``GL3LLC.LocalTypes.ClassicalInput.induce,
    ``GL3LLC.LocalTypes.ClassicalInput.minimal_groups,
    ``GL3LLC.LocalTypes.ClassicalInput.tensor,
    ``GL3LLC.LocalTypes.Stratum.extensions,
    ``GL3LLC.LocalTypes.Stratum.groups,
    ``GL3LLC.LocalTypes.Stratum.residueMap,
    ``GL3LLC.LocalTypes.Stratum.simple,
    ``GL3LLC.AffineEtale.Local.artinSchreier,
    ``GL3LLC.AffineEtale.Local.kummer,
    ``GL3LLC.Full.LocalStandard.Two.induction11,
    ``GL3LLC.Full.LocalStandard.Two.linked_pair,
    ``GL3LLC.Full.LocalStandard.casselman_pairing,
    ``GL3LLC.Full.LocalStandard.commute_last,
    ``GL3LLC.Full.LocalStandard.datum,
    ``GL3LLC.Full.LocalStandard.datum_iso,
    ``GL3LLC.Full.LocalStandard.dual_roots,
    ``GL3LLC.Full.LocalStandard.flags_induction,
    ``GL3LLC.Full.LocalStandard.induction111,
    ``GL3LLC.Full.LocalStandard.induction12,
    ``GL3LLC.Full.LocalStandard.induction21,
    ``GL3LLC.Full.LocalStandard.lattice_test,
    ``GL3LLC.Full.LocalStandard.linked_segment,
    ``GL3LLC.Full.LocalStandard.linked_singletons,
    ``GL3LLC.Full.LocalStandard.opposite_embedding,
    ``GL3LLC.Full.LocalStandard.pole_obstruction,
    ``GL3LLC.Full.LocalStandard.rectangle_test,
    ``GL3LLC.Full.LocalStandard.segment_projection,
    ``GL3LLC.Full.LocalStandard.square_integrable_mod_center,
    ``GL3LLC.Full.LocalStandard.standard_class,
    ``GL3LLC.Full.LocalStandard.standard_super_three,
    ``GL3LLC.Full.LocalStandard.standard_super_two,
    ``GL3LLC.Full.LocalStandard.steinberg_irreducible,
    ``GL3LLC.Full.LocalStandard.transpose_inverse,
    ``GL3LLC.Full.LocalStandard.unlinked_super,
    ``GL3LLC.LocalRam.ClassicalInput.local_type,
    ``GL3LLC.LocalRam.ClassicalInput.variation,
    ``GL3LLC.LocalUnram.ClassicalType.finite_construction,
    ``GL3LLC.LocalUnram.ClassicalType.induced_basis,
    ``GL3LLC.LocalUnram.ClassicalType.original_values,
    ``GL3LLC.LocalUnram.ClassicalType.original_green,
    ``GL3LLC.LocalUnram.ClassicalType.original_weights,
    ``GL3LLC.LocalUnram.ClassicalType.original_model,
    ``GL3LLC.LocalUnram.ClassicalType.bh_level_one,
    ``GL3LLC.LocalUnram.ClassicalType.bh_positive,
    ``GL3LLC.LocalUnram.ClassicalType.finite_induction,
    ``GL3LLC.LocalUnram.GJ.theorem_3_3,
    ``GL3LLC.RankThree.LocalCount.koch_general_position,
    ``GL3LLC.RankThree.LocalPair.naive_twist]
  let excluded : List Name := [
    ``sorryAx,
    ``GL3LLC.Fourier.LinearFamily.Classical.lisse_germ,
    ``GL3LLC.CloseFields.deligne,
    ``GL3LLC.LocalUnram.ClassicalType.green_row,
    ``GL3LLC.LocalUnram.ClassicalType.positive_induction,
    ``GL3LLC.LocalUnram.ClassicalType.normalized_induction,
    ``GL3LLC.LocalUnram.ClassicalType.compact_induction,
    ``GL3LLC.LocalUnram.ClassicalType.normalized_model,
    ``GL3LLC.LocalUnram.ClassicalType.compact_normalized,
    ``GL3LLC.LocalUnram.ClassicalType.construction,
    ``GL3LLC.LocalUnram.ClassicalType.cuspidal,
    ``GL3LLC.LocalUnram.ClassicalType.elliptic,
    ``GL3LLC.LocalUnram.ClassicalType.scalar,
    ``GL3LLC.LocalUnram.functional_equation,
    ``GL3LLC.AffineEtale.chebotarev,
    ``GL3LLC.AffineEtale.generic_surjective,
    ``GL3LLC.CloseFields.approximation,
    ``GL3LLC.CloseFields.kazhdan,
    ``GL3LLC.Fourier.Laumon.cycles_det,
    ``GL3LLC.Full.GeneralBlocks.uncentered_blocks,
    ``GL3LLC.Full.jacquet,
    ``GL3LLC.RankThree.BH.correspondence,
    ``GL3LLC.RankThree.BH.epsilon,
    ``GL3LLC.RankThree.BH.rectifier,
    ``GL3LLC.RankThree.BH.scalar,
    ``GL3LLC.RankThree.BH.twist,
    ``GL3LLC.RankThree.Division.exponent,
    ``GL3LLC.RankThree.Division.jacquet_langlands,
    ``GL3LLC.RankThree.Division.koch,
    ``GL3LLC.RankThree.division_exists]
  let mut permitted : NameSet := {}
  for ax in foundations ++ earlier ++ localInputs do
    if excluded.contains ax || permitted.contains ax || !(← getConstInfo ax).isAxiom then
      throwError "Invalid ledger entry {ax}"
    permitted := permitted.insert ax
  let mut seen : NameSet := {}
  let mut inputs : NameSet := {}
  let mut previous := 0
  unless rows.size == 101 do throwError "Review the number of statements"
  for (line,names) in rows do
    if line ≤ previous || names.isEmpty then throwError "Invalid row at {line}"
    previous := line
    for n in names do
      if seen.contains n then continue
      seen := seen.insert n
      for ax in ← collectAxioms n do
        unless permitted.contains ax do
          throwError "Unlisted dependency {ax} for {n} at line {line}"
        inputs := inputs.insert ax
  for ax in permitted do
    unless inputs.contains ax do throwError "Remove unused ledger entry {ax}"
  -- These calculations are independent even of the cited local inputs.
  for n in [``GL3LLC.Dyadic.root, ``GL3LLC.Full.LocalStandard.cartan_volume,
            ``GL3LLC.LocalUnram.DVR.transverse_sum, ``GL3LLC.LocalUnram.FiniteType.matrix_gauss,
            ``GL3LLC.LocalTypes.Stratum.reductions,
            ``GL3LLC.LocalTypes.scalar_induction,
            ``GL3LLC.LocalUnram.Skew.Frame.cross_perp,
            ``GL3LLC.LocalUnram.Skew.Frame.zero_diagonal,
            ``GL3LLC.LocalUnram.Skew.Frame.of_perp,
            ``GL3LLC.LocalUnram.Skew.transverseEquiv,
            ``GL3LLC.LocalUnram.Skew.det_unit,
            ``GL3LLC.LocalUnram.Skew.det_eval,
            ``GL3LLC.LocalUnram.Skew.det_congr,
            ``GL3LLC.LocalUnram.Skew.integral_transverse_sum,
            ``GL3LLC.Fourier.RayLine.symbol_signed,
            ``GL3LLC.Fourier.RayLine.extend_mul,
            ``GL3LLC.Fourier.RayLine.eigentensor_eq,
            ``GL3LLC.Fourier.RayLine.tame_trace,
            ``GL3LLC.Fourier.RayLine.wild_trace,
            ``GL3LLC.Fourier.RayLine.tensor_germs,
            ``GL3LLC.Fourier.RayLine.tensor_point,
            ``GL3LLC.Fourier.RayLine.tensor_cycle,
            ``GL3LLC.Fourier.RelativeSection.signed_base,
            ``GL3LLC.Fourier.RelativeSection.unit_of_constant_order,
            ``GL3LLC.Fourier.Geometry.Adic.Change.restrict_comp,
            ``GL3LLC.CubicParameter.companion_unique,
            ``GL3LLC.CubicParameter.companion_properties,
            ``GL3LLC.CubicParameter.old_normalization,
            ``GL3LLC.CloseFields.Proximity.identified_iff_push,
            ``GL3LLC.Fourier.RayLine.angular_formula,
            ``GL3LLC.Fourier.RayLine.closed_formula,
            ``GL3LLC.LocalTypes.glue,
            ``GL3LLC.LocalUnram.Top.nonscalar,
            ``GL3LLC.LocalUnram.Top.minimal_twist,
            ``GL3LLC.LocalUnram.primitive,
            ``GL3LLC.LocalUnram.wild_determinant,
            ``GL3LLC.LocalUnram.ClassicalType.trace_inflate,
            ``GL3LLC.LocalUnram.ClassicalType.inflate_irreducible,
            ``GL3LLC.LocalUnram.ClassicalType.det_embed,
            ``GL3LLC.LocalUnram.ClassicalType.torus_twist,
            ``GL3LLC.LocalUnram.ClassicalType.det_act,
            ``GL3LLC.LocalUnram.TypeDegree.count,
            ``GL3LLC.LocalUnram.Weights.trace,
            ``GL3LLC.LocalUnram.torusWeight,
            ``GL3LLC.LocalUnram.no_fixed_matrix,
            ``GL3LLC.LocalUnram.Jordan.fieldTable,
            ``GL3LLC.LocalUnram.Residue.field_table,
            ``GL3LLC.LocalUnram.EllipticCoord.table,
            ``GL3LLC.LocalUnram.Skew.frame,
            ``GL3LLC.LocalUnram.Skew.span,
            ``GL3LLC.LocalUnram.Skew.Induced.block,
            ``GL3LLC.LocalUnram.Skew.Chart.table,
            ``GL3LLC.LocalUnram.Skew.Chart.translation,
            ``GL3LLC.Fourier.Quartic.polar_expansion,
            ``GL3LLC.Fourier.Quartic.Profile.finite_chart_centered,
            ``GL3LLC.LocalUnram.Compact.combine_bijective,
            ``GL3LLC.LocalUnram.Compact.uniformizer,
            ``GL3LLC.LocalUnram.Compact.project_incl,
            ``GL3LLC.LocalUnram.Compact.extend_incl,
            ``GL3LLC.LocalUnram.Compact.project_surj,
            ``GL3LLC.LocalUnram.Compact.flatten_injective,
            ``GL3LLC.LocalUnram.Compact.flatten_surjective,
            ``GL3LLC.LocalUnram.Compact.transitive,
            ``GL3LLC.LocalUnram.Compact.repCongr,
            ``GL3LLC.LocalUnram.Compact.pullCongr,
            ``GL3LLC.LocalUnram.Compact.bidual,
            ``GL3LLC.LocalUnram.Compact.of_inflated,
            ``GL3LLC.LocalUnram.Compact.of_smaller,
            ``GL3LLC.LocalUnram.Compact.torus_one,
            ``GL3LLC.LocalUnram.Compact.Jone_iff,
            ``GL3LLC.LocalUnram.Compact.strip,
            ``GL3LLC.LocalUnram.Compact.tame_unique,
            ``GL3LLC.LocalUnram.Compact.determinant_lift,
            ``GL3LLC.LocalUnram.Compact.scalar_action,
            ``GL3LLC.LocalUnram.Wild.principal_card,
            ``GL3LLC.LocalUnram.Wild.unit_card,
            ``GL3LLC.LocalUnram.Wild.quotient,
            ``GL3LLC.LocalUnram.Wild.tame_det,
            ``GL3LLC.LocalUnram.Wild.normalized,
            ``GL3LLC.LocalUnram.ClassicalType.det_reduction,
            ``GL3LLC.LocalUnram.ClassicalType.twist_coefficient,
            ``GL3LLC.LocalUnram.ClassicalType.twist_compact,
            ``GL3LLC.LocalUnram.Model.coefficient,
            ``GL3LLC.LocalUnram.GJ.lift_schwartz,
            ``GL3LLC.LocalUnram.GJ.fourier_scaled,
            ``GL3LLC.LocalUnram.GJ.box_volume,
            ``GL3LLC.LocalUnram.GJ.fiber_nonzero,
            ``GL3LLC.LocalUnram.GJ.sum_data,
            ``GL3LLC.LocalUnram.GJ.primal,
            ``GL3LLC.LocalUnram.GJ.dual_integral,
            ``GL3LLC.LocalRam.Orbit.affine] do
    for ax in ← collectAxioms n do
      unless foundations.contains ax do throwError "Unexpected axiom {ax} in {n}"
  -- Keep the finite calculation independent of compact induction and
  -- of every local functional equation. Conversely the passage to the
  -- finite quotient takes arbitrary compact coefficients, without a type.
  let finiteInputs : List Name := [
    ``GL3LLC.LocalUnram.ClassicalType.finite_construction,
    ``GL3LLC.LocalUnram.ClassicalType.induced_basis,
    ``GL3LLC.LocalUnram.ClassicalType.original_values,
    ``GL3LLC.LocalUnram.ClassicalType.original_green,
    ``GL3LLC.LocalUnram.ClassicalType.original_weights,
    ``GL3LLC.LocalUnram.ClassicalType.original_model]
  let equationInputs : List Name := [
    ``GL3LLC.GodementJacquet.central,
    ``GL3LLC.Section17ClassicalDepth.swanConductor,
    ``GL3LLC.LocalUnram.GJ.theorem_3_3]
  -- In positive depth neither Green's character table nor the
  -- level-one BH input may enter the identification.
  let positive : List Name := [
    ``GL3LLC.LocalWeil.inclusion_exists,
    ``GL3LLC.LocalWeil.projection_surjective,
    ``GL3LLC.LocalWeil.recMap,
    ``GL3LLC.LocalWeil.recMap_conjugation,
    ``GL3LLC.LocalWeil.recMap_inclusion,
    ``GL3LLC.LocalWeil.reciprocity,
    ``GL3LLC.RankThree.BH.induction_irreducible,
    ``GL3LLC.RankThree.BH.naive,
    ``GL3LLC.LocalUnram.ClassicalType.finite_construction,
    ``GL3LLC.LocalUnram.ClassicalType.finite_induction,
    ``GL3LLC.LocalUnram.ClassicalType.bh_positive]
  let levelOne : List Name := [
    ``GL3LLC.LocalUnram.ClassicalType.original_green,
    ``GL3LLC.LocalUnram.ClassicalType.original_values,
    ``GL3LLC.LocalUnram.ClassicalType.bh_level_one]
  for (n, allowed) in [
      (``GL3LLC.LocalUnram.ClassicalType.positive_induction, positive),
      (``GL3LLC.LocalUnram.ClassicalType.compact_induction, positive ++ levelOne),
      (``GL3LLC.LocalUnram.ClassicalType.normalized_model, positive ++ levelOne),
      (``GL3LLC.LocalUnram.ClassicalType.matrix_gauss_explicit, finiteInputs),
      (``GL3LLC.LocalUnram.functional_equation, equationInputs)] do
    let axs ← collectAxioms n
    for ax in axs do
      unless foundations.contains ax || allowed.contains ax do
        throwError "Unexpected input {ax} in {n}"
    for ax in allowed do
      unless axs.contains ax do throwError "Review unused input {ax} in {n}"
  for n in [``GL3LLC.LocalUnram.ClassicalType.original_degree,
            ``GL3LLC.LocalUnram.ClassicalType.dual_irreducible,
            ``GL3LLC.LocalUnram.ClassicalType.trace_twist,
            ``GL3LLC.LocalUnram.ClassicalType.regular_values,
            ``GL3LLC.LocalUnram.ClassicalType.strong_cuspidal,
            ``GL3LLC.LocalUnram.ClassicalType.green,
            ``GL3LLC.LocalUnram.ClassicalType.regular_table,
            ``GL3LLC.LocalUnram.ClassicalType.cuspidal,
            ``GL3LLC.LocalUnram.ClassicalType.elliptic,
            ``GL3LLC.LocalUnram.ClassicalType.inducing_model,
            ``GL3LLC.LocalUnram.ClassicalType.scalar,
            ``GL3LLC.LocalUnram.ClassicalType.scalar_restriction,
            ``GL3LLC.LocalUnram.ClassicalType.finite_type,
            ``GL3LLC.LocalUnram.ClassicalType.matrix_gauss_explicit,
            ``GL3LLC.LocalUnram.ClassicalType.green_row,
            ``GL3LLC.LocalUnram.ClassicalType.positive_induction,
            ``GL3LLC.LocalUnram.ClassicalType.normalized_induction,
            ``GL3LLC.LocalUnram.ClassicalType.compact_induction,
            ``GL3LLC.LocalUnram.ClassicalType.normalized_model,
            ``GL3LLC.LocalUnram.ClassicalType.compact_normalized,
            ``GL3LLC.LocalUnram.ClassicalType.compact_trace,
            ``GL3LLC.LocalUnram.GJ.laurent_equation,
            ``GL3LLC.LocalUnram.functional_equation,
            ``GL3LLC.LocalUnram.first_shell] do
    unless (← getConstInfo n).isTheorem do throwError "Expected a proof for {n}"
  -- A change from a proof to a postulate must fail even if the
  -- ledger is edited. Definitions and equivalences are checked above.
  for n in [``GL3LLC.Full.General.Proper.supercuspidal_iff,
            ``GL3LLC.Full.General.Proper.main,
            ``GL3LLC.LocalTypes.stratum_groups,
            ``GL3LLC.LocalTypes.Stratum.reductions,
            ``GL3LLC.LocalTypes.classification,
            ``GL3LLC.LocalTypes.classification_iff,
            ``GL3LLC.LocalTypes.scalar_induction,
            ``GL3LLC.LocalTypes.extension_type,
            ``GL3LLC.LocalTypes.every_extension,
            ``GL3LLC.LocalTypes.extension_conjugacy,
            ``GL3LLC.LocalTypes.minimal_iff,
            ``GL3LLC.LocalUnram.Skew.Frame.cross_perp,
            ``GL3LLC.LocalUnram.Skew.Frame.zero_diagonal,
            ``GL3LLC.LocalUnram.Skew.Frame.of_perp,
            ``GL3LLC.LocalUnram.Skew.det_unit,
            ``GL3LLC.LocalUnram.Skew.det_eval,
            ``GL3LLC.LocalUnram.Skew.det_congr,
            ``GL3LLC.LocalUnram.Skew.integral_transverse_sum,
            ``GL3LLC.Fourier.RayLine.symbol_signed,
            ``GL3LLC.Fourier.RayLine.signed_action,
            ``GL3LLC.Fourier.RayLine.polar_factor,
            ``GL3LLC.Fourier.RayLine.extend_mul,
            ``GL3LLC.Fourier.RayLine.eigentensor_eq,
            ``GL3LLC.Fourier.RayLine.tame_trace,
            ``GL3LLC.Fourier.RayLine.wild_trace,
            ``GL3LLC.Fourier.RayLine.tensor_germs,
            ``GL3LLC.Fourier.RayLine.tensor_point,
            ``GL3LLC.Fourier.RayLine.tensor_cycle,
            ``GL3LLC.Fourier.LinearFamily.fixed_germ,
            ``GL3LLC.Fourier.LinearFamily.cohomology_fixed,
            ``GL3LLC.Fourier.RelativeSection.signed_base,
            ``GL3LLC.Fourier.RelativeSection.tame_independent,
            ``GL3LLC.Fourier.RelativeSection.tame_symbol,
            ``GL3LLC.Fourier.RelativeSection.tame_adic,
            ``GL3LLC.Fourier.RelativeSection.trait_action,
            ``GL3LLC.Fourier.RelativeSection.unit_of_constant_order,
            ``GL3LLC.Fourier.RelativeSection.evaluation_family,
            ``GL3LLC.Fourier.RelativeSection.evaluation_constants,
            ``GL3LLC.Fourier.RelativeSection.evaluation_adic,
            ``GL3LLC.Fourier.RelativeSection.ev_mul,
            ``GL3LLC.Fourier.RelativeSection.ev_jet,
            ``GL3LLC.Fourier.Geometry.Adic.proposition_11_5_geometric,
            ``GL3LLC.Fourier.Geometry.Adic.geometric_generic,
            ``GL3LLC.Fourier.Geometry.Adic.Geometric.swan_bound,
            ``GL3LLC.Fourier.Geometry.Adic.Change.restrict_comp,
            ``GL3LLC.Fourier.Geometry.Adic.Change.pull_comp,
            ``GL3LLC.Fourier.Geometry.Adic.Change.pulledFibre_eq,
            ``GL3LLC.Fourier.Geometry.Adic.Change.pull_quotient,
            ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.reduction_pull,
            ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.reduction_change,
            ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.reduction_lc,
            ``GL3LLC.Fourier.Geometry.Adic.Change.universal,
            ``GL3LLC.Fourier.Component.Henselian.maps,
            ``GL3LLC.Fourier.Component.Henselian.cross,
            ``GL3LLC.Fourier.Component.Henselian.polynomial_maps,
            ``GL3LLC.Fourier.Component.Henselian.quadratic_quartic,
            ``GL3LLC.Fourier.Component.Henselian.disjoint_sum,
            ``GL3LLC.Fourier.Component.Henselian.Realization.intertwines,
            ``GL3LLC.Fourier.Component.Henselian.Realization.induced_intertwines,
            ``GL3LLC.Fourier.Component.Henselian.Realization.equivariance,
            ``GL3LLC.CubicParameter.companion_unique,
            ``GL3LLC.CubicParameter.companion_properties,
            ``GL3LLC.CubicParameter.old_normalization,
            ``GL3LLC.CubicParameter.boundary_prescribed,
            ``GL3LLC.CubicParameter.boundary_initial_at,
            ``GL3LLC.CubicParameter.boundary_witness,
            ``GL3LLC.CubicParameter.normalized_at_root,
            ``GL3LLC.CubicParameter.cyclic_at_root,
            ``GL3LLC.CubicParameter.tame_witness,
            ``GL3LLC.BoundaryTameBase.normalized_primed_root,
            ``GL3LLC.BoundaryTameBase.cyclic_twists_at,
            ``GL3LLC.Full.General.classification,
            ``GL3LLC.Full.General.independent,
            ``GL3LLC.Full.General.exponent_unique,
            ``GL3LLC.Full.General.Factors.rank_two,
            ``GL3LLC.Full.General.Factors.rank_three,
            ``GL3LLC.CloseFields.Proximity.RegularWeight.induces,
            ``GL3LLC.CloseFields.Proximity.RegularTypeClass.induction_iff,
            ``GL3LLC.CloseFields.Proximity.regular_type_bijection,
            ``GL3LLC.CloseFields.Proximity.regular_type_transport,
            ``GL3LLC.CloseFields.Proximity.central_value_bijection,
            ``GL3LLC.CloseFields.Proximity.RegularTypeClass.induction_scalar_iff,
            ``GL3LLC.CloseFields.Proximity.RegularTypeClass.central_count,
            ``GL3LLC.CloseFields.Proximity.identified_iff_push,
            ``GL3LLC.NormPullbackConstants.any_rank,
            ``GL3LLC.Fourier.RayLine.asw_unique,
            ``GL3LLC.Fourier.RayLine.kummer_unique,
            ``GL3LLC.Fourier.RayLine.angular_formula,
            ``GL3LLC.Fourier.RayLine.closed_formula,
            ``GL3LLC.Fourier.RayLine.factors_exist,
            ``GL3LLC.Fourier.RayLine.identify,
            ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.chart_spec,
            ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.chart_comp,
            ``GL3LLC.Fourier.Geometry.Adic.Change.Frame.scheme_change,
            ``GL3LLC.Fourier.Geometry.Adic.hasFrames,
            ``GL3LLC.Fourier.Geometry.Adic.proposition_11_5_torsors,
            ``GL3LLC.LocalTypes.glue,
            ``GL3LLC.LocalTypes.Stratum.scalar_extension,
            ``GL3LLC.LocalTypes.center_mem,
            ``GL3LLC.LocalTypes.compact_classification,
            ``GL3LLC.LocalTypes.positive_extension,
            ``GL3LLC.LocalTypes.zero_extension] do
    unless (← getConstInfo n).isTheorem do throwError "Expected a proof for {n}"
  let top := ``GL3LLC.PureLocal.Full.full_GL3_correspondence
  let deps ← collectAxioms top
  for ax in deps do
    if (`GL3LLC.CloseFields).isPrefixOf ax then throwError "Appendix dependency {ax}"
  let general := ``GL3LLC.DirectCheck.Checked.Fourier.Geometry.Adic.proposition_11_5
  for n in [general, ``GL3LLC.Fourier.Geometry.Adic.proposition_11_5_torsors,
            ``GL3LLC.Fourier.LinearFamily.cohomology_fixed] do
    for ax in ← collectAxioms n do
      if ax == ``GL3LLC.Fourier.Geometry.Classical.coeff then
        throwError "Unexpected restriction in the coefficient assertion"
  for (a,b) in [(top, ``GL3LLC.Full.full_GL3_correspondence),
    (``GL3LLC.RankThree.Direct.supercuspidal, ``GL3LLC.RankThree.supercuspidal),
    (``GL3LLC.Full.LocalStandard.jacquet, ``GL3LLC.Full.jacquet),
    (``GL3LLC.Full.LocalStandard.J_factors, ``GL3LLC.Full.J_factors),
    (``GL3LLC.CloseFields.Proximity.exists_transport_of_quotient, ``GL3LLC.CloseFields.Proximity.exists_transport),
    (``GL3LLC.CloseFields.local_small_conductor_comparison_of_quotient, ``GL3LLC.CloseFields.small_conductor_comparison),
    (``GL3LLC.AffineEtale.Local.detect, ``GL3LLC.AffineEtale.detect),
    (``GL3LLC.PureLocal.Full.determinant_and_steinberg, ``GL3LLC.Full.determinant_and_steinberg),
    (general, ``GL3LLC.Fourier.Geometry.Adic.proposition_11_5)] do
    unless ← Meta.isDefEq (← getConstInfo a).type (← getConstInfo b).type do
      throwError "Statement changed at {a} relative to {b}"
  unless seen.size == 707 && earlier.length == 183 && localInputs.length == 75 &&
      deps.size == 195 do throwError "Refresh the manuscript and dependency totals"
  logInfo m!"{rows.size} entries, {seen.size} declarations, {foundations.length} foundational axioms, {earlier.length} earlier and {localInputs.length} additional external inputs. Full theorem uses {deps.size} axioms including foundations."

end GL3LLC.LocalVerification

assert_no_sorry GL3LLC.RankThree.Direct.supercuspidal
assert_no_sorry GL3LLC.CloseFields.local_small_conductor_comparison_of_quotient
assert_no_sorry GL3LLC.CloseFields.local_small_conductor_comparison_with_fourier
assert_no_sorry GL3LLC.LocalUnram.ClassicalType.compact_induction
assert_no_sorry GL3LLC.DirectCheck.Checked.Fourier.Geometry.Adic.proposition_11_5
assert_no_sorry GL3LLC.PureLocal.Full.full_GL3_correspondence
#print axioms GL3LLC.PureLocal.Full.full_GL3_correspondence
