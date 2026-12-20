import GL3LLC.ManuscriptLocalAudit
import GL3LLC.ManuscriptFourierAudit
import GL3LLC.ManuscriptMixedAudit
import GL3LLC.ManuscriptGlobalAudit
import Mathlib.Util.AssertNoSorry

/-
# GL₃ manuscript audit of an earlier draft

Historical target (current index in GL3LLC.LocalVerification)
SHA-256  35d84ec6fa1b0a81f0b923c885feb37089e4b98d45367350f9d1688f665cd5d4

There are 94 formal statements, including the introductory restatement, and
three remarks. All 73 labelled equations are indexed at the end of this note.
The status applies to the proof or citation used in this GL₃ project.

The 94 statements comprise 33 direct proofs, 54 variants and 7 citation-led
results. One of the three remarks also has a proof variant, giving 55 entries
in the differences list.

“proved” records the same argument up to implementation details. “variant”
records a different proof, a different reduction, or a substantial change of
generality or order of steps. These include smaller local differences as well
as independent proofs. “cited” identifies a result supplied by the literature.
“remark” marks explanatory material. A remark with a mathematical proof
difference is included under “variant”. The detailed rows give the precise
scope and Lean declarations. No earlier correct proof was replaced.

The classical results at L599 and L618 enter through the simple-type inputs
needed for GL₃, including minimal cubic occurrence and the conductor. Their
full general classifications are external. At L4072 the Langlands quotient
input has total dimension three. All three are classical references in the
paper. At L426 the project takes the Godement–Jacquet functional equation
in its required special cases, including the higher-rank fixed-vector test.
The integral Fourier family is realized with ℓ = 2. The coefficient change
arguments state their own more general hypotheses.

## How to compare proofs

L numbers refer to the frozen TeX file. Each entry describes the Lean route.
For the formal declarations use the statement index below. The part and
line identify the single detailed row in GL3LLC/Manuscript<Part>Audit.lean.
The corresponding machine checks follow this note. The input list links
each project axiom to its entry in GL3LLC/CitedInputSources.lean.

## Local results and the deep case

L199  Induction and duality of local factors
The induction calculation uses the trace dual of the different. For epsilon duality, Lean
applies the general inverse formula and scales the additive character by −1. The paper extends
character duality by induction.

L249  Refined Swan conductor
Lean starts with the Deligne–Henniart variation parameter, then proves uniqueness modulo
principal units by finite duality and determines its order by Frobenius.

L297  Finite formula for rank-one local constants
Finite Fourier inversion at one computes the Gauss norm in place of Parseval.

L308  Stationary summation
The odd sum allows arbitrary residue lifts. For the tame twisting identity Lean applies the
general wild-line formula instead of comparing stationary sums.

L341  Induction constant of a cubic extension
In the noncyclic cubic case, the trace-zero evaluation uses Fröhlich–Queyrut in place of the
explicit stationary sum.

L363  Galois epsilon congruence
Lean cubes the fractional-power form of Henniart’s congruence and uses the fourth-power
identity for the Gaussian.

L400  Tame restriction of local constants
The determinant of an induced line gives virtual cancellation directly. Permutation duality
yields the fourth power of the induction constant in a larger range.

L435  Inertia and unramified normalization
A reducible inertia restriction supplies a self-twist through the cyclic quotient. Its order
divides both rank and conductor, avoiding Clifford induction over an unramified extension.

L545  Essentially tame correspondence (Bushnell–Henniart)
Lean uses the unramified self-twist count on both sides of the essentially tame correspondence
and obtains the scalar restriction by the induced determinant.

L631  Minimal cubic strata
Lean transports the adapted weight space back to the original simple character for the index
formula and exhibits the level m+1 fixed vector in the inducing line model. The general
conjugacy classification is a classical input.

L657  Cubic induction
Coset eigenvectors handle the cyclic criterion. Trace estimates exclude norm pullback directly,
avoiding a discriminant extension.

L676  Primitive rank-one reduction
Wild self-twists supply a two-power Galois extension and cyclic induction without the
projective image classification or the subgroup calculation in SL₂.

L745  Even-depth character model
Rotation on the scalar quotient isolates the line. Lean uses the matrix pairing, averaging and
independence of characters to prove occurrence and uniqueness.

L792  Adapted character parametrization
The weight space and intertwining give both exhaustion and uniqueness for a fixed adapted
presentation.

L962  Unramified-cubic correspondence
Lean composes the automorphic orbit bijection through the Weil orbit and the Bushnell–Henniart
naive map. Coprimality eliminates the rectifier in the unramified case.

L1013  Quadratic constants for a totally ramified cubic extension
The finite phase identity gives the quadratic square and a dual generator identifies the trace
image. The comparison allows arbitrary integral S.

L1168  Deep separable comparison
Irreducibility follows from the conductor calculation for all twists, independently of the
earlier cubic induction criterion.

## Equal characteristic and Fourier transforms

L1235  Standard Artin–Schreier–Witt representatives and unit evaluation
The paper uses the Artin–Schreier–Witt exact sequence and reduces polar monomials. Lean
separates characters and counts the possibilities at a fixed length. A principal square root
inverts the quadratic truncation.

L1275  Change of cubic embedding
A finite-rank trace across the Laurent series cutoff gives the connection and residue identity.
The paper changes connections and computes in coordinates.

L1358  Tame induction and the Fourier parameter
The paper passes to an unramified extension to separate conjugates. Lean uses the norm and Swan
conductor to check admissibility and deduces irreducibility on inertia.

L1490  Local monodromy and zero-cycle traces
Lean uses a principal idèle and descends the product of conjugate factors in the three-factor
trace computation, including repeated points.

L1548  Relative Fourier transform and determinant evaluation
Lean uses the lisse system and its germ as a classical Laumon input. It computes the
determinant separately by stationary phase and tests a tame line on u+1.

L1580  Rank-one determinant–epsilon identity
A finite sum with the conductor power of the parameter replaces the choice of a leading
additive coefficient.

L1659  Determinant ratios for polynomial phases
A tuple bijection separates the common Newton sum and the linear determinant at −1 before
evaluating the scalar in the symmetric-polynomial comparison.

L1758  Finite-extension formula for Fourier determinants
Power traces of the generic and special stalks count branches separately even over coincident
critical values. Hensel approximation handles formal parameters.

L1806  Induction compatibility of Fourier and epsilon invariants
Lean splits induction into totally ramified and constant-field steps and treats the latter by
cyclic Frobenius blocks and cancellation for equal ranks.

L1853  Determinant–epsilon identity
The original Lean proof invokes Laumon 3.5.1.1. The separate Stationary proof follows the
induced-character argument using dimension-zero Brauer induction and restoring the unramified
twist. It still uses local Fourier and stationary-phase results.

L1936  Deformation of normalized cubic data
Lean shifts one Witt position for the Legendre computation and removes the auxiliary constant
twist. It checks the residual vector over the relative ring before specialization.

L1983  Fourier determinant families
A monomial direct image and reciprocal coordinates handle the second transform. Lean checks
determinant specialization by traces of powers. The integral argument uses 2-adic coefficients
and splits adjacent differentials for nonflat finite coefficient changes.

L2066  Determinant and local factors of the Fourier parameter
The paper compares two determinant lines. Lean specializes the second symbol and obtains the
determinant from weighted twisted factors. It constructs both lines separately.

L2127  Component maps for Fourier cohomology
The composite is proved for general open adjunctions. Duality with the negative polynomial and
the Euler characteristic give the clean extension and dimension for any positive degree prime
to the characteristic.

L2149  Quartic component of the Fourier parameter
Lean treats the two small Swan conductors together on a common finite chart. Degree-one
cohomology gives the two component isomorphisms with the inverse Gaussian factor restored.

L2238  Tame extension of the Fourier construction
Lean proves adaptedness by estimating the norm remainder and trace. Disjoint translates isolate
the sheet through one and prove stability there.

L2426  Equal-characteristic comparison
Excluding involutions on thirteenth roots proves odd order of the normal closure. Lean makes
the degree-four and degree-thirteen descent explicit with exponents 16 and 13.

## Mixed characteristic

L2670  Stability of the correction character
The paper compares polynomial uniformizers and powers. Lean proves radical compatibility of the
two embeddings, transfers the leading digit by Hensel normalization, and compares the
correction in the common Iwahori quotient.

L2765  Different of a cubic parameter
Trace duality gives the derivative order directly in place of computing the discriminant of a
rescaled basis.

L2775  Trace-zero adapted parameter
At m = 2h and w = h, Lean uses the trace of the squared perturbation to show the pure companion
fails adaptedness. The paper exhibits different character values as a scalar varies.

L2865  Boundary parameter and correction character
Lean normalizes the new parameter first and matches the old uniformizer to it. A separate
transport argument handles a prescribed original digit.

L2935  Initial boundary inducing character
The conductor of the correction proves non-adaptedness of the initial parameter. The paper uses
the fact that t = 1 cannot solve the residue quartic.

L3014  Normalized boundary inducing character
Lean descends the partial data first and then lifts the full character by a cube-compatibility
lemma.

L3202  High twists in the cyclic case
Squaring the tame restriction identity removes the quadratic ambiguity before the three-primary
argument. This avoids a separate refined-class test.

L3278  Second character quotient in the cyclic case
Two independent self-twists and the dimension bound yield nine self-twists. The paper writes
down the projective matrices.

L3313  Boundary quartic and cyclic conjugation quotient
A relation between opposite root differences excludes a Frobenius four-cycle in place of the
discriminant parity argument.

L3364  Automorphic self-twist bound
A rank-one translation combines the trace terms before bounding the number of possible shifts
by nine.

L3457  Tame splitting field for the boundary construction
The pure case uses a quadratic tower. For the nonzero rootless case signed root ratios and
Frobenius determine the cyclic quartic and ramification parity.

L3536  Self-twists after tame base change
Hensel splitting of the quadratic factor over the cubic replaces the full discriminant
expansion. The trace digits give the alternating form over the prime field.

L3591  Galois invariance and descent
Lean tests Galois invariance directly on twisted automorphic factors. The paper uses invariance
of the character model.

L3628  Tame descent in the remaining boundary cases
The fourth-power restriction identity and the three-primary argument handle all depths
together. The high-twist identity also has a separate proof.

L3709  Primitivity and the boundary quartic
A stable line would be forced by a permuted decomposition. The faithful order-four
determinant-one action excludes that line without counting quartic orbits.

L3725  Mixed-characteristic construction
In the even rooted overlap with s₀ = 0, Lean also permits direct induction. The manuscript
proof selects descent.

## Correspondence, parameters and close fields

L3745  Supercuspidal correspondence for all local fields
In characteristic three the main Lean proof transports bounded twists by close fields and
extracts a common match in a finite normalized set. The paper constructs the match by Fourier
transformation. Lean also proves the explicit Fourier description for all adapted
presentations.

L3810  Regular compact induction and counting
Affine Bruhat reduction and tests on three matrix entries force the normalizer. The paper uses
trace-dual intersections and a common cubic element.

L3857  Normalized Weil count
The mixed numerical comparison supplies the normalized count. In equal characteristic Lean has
both Deligne transport and the paper’s direct Fourier-orbit count.

L3914  Weil conductor lowering
A common tame extension argument fixes a nontrivial self-twist of wild inertia and yields
cyclic induction. The paper first separates the primitive and imprimitive cases.

L4000  Weil–Deligne block decomposition
The paper constructs homogeneous Jordan chains. Lean cites the classical uncentered
decomposition, checks the change of weights and uniqueness after twisting, and separately
proves rank inversion for chains.

## Statement index

TeX line | status | part and Lean line | label or title
L77 | proved | Global:253 | Main theorem
L199 | variant | Local:23 | prop:induction-duality
L229 | cited | Local:24 | thm:DH
L249 | variant | Local:25 | cor:rsw
L274 | proved | Local:26 | lem:single-break
L289 | cited | Local:27 | thm:converse
L297 | variant | Local:28 | lem:rank-one-finite-formula
L308 | variant | Local:29 | lem:stationary
L341 | variant | Local:30 | lem:sep-induction-constant
L363 | variant | Local:31 | lem:coprime-local-descent
L390 | proved | Local:32 | prop:cubic-source-congruence
L400 | variant | Local:33 | lem:tame-local-constant-restriction
L435 | variant | Local:34 | lem:general-inertia
L457 | proved | Local:35 | lem:general-self-twists
L486 | proved | Local:36 | prop:general-determinant-descent
L526 | cited | Local:37 | prop:admissible-pair-parametrizations
L545 | variant | Local:38 | thm:prime-to-three-supercuspidal
L599 | cited | Local:39 | prop:simple-character-extensions
L618 | cited | Local:40 | thm:all-supercuspidals
L631 | variant | Local:41 | prop:minimal-cubic-types
L657 | variant | Local:42 | prop:imprimitive-list
L676 | variant | Local:43 | prop:primitive-rank-one
L745 | variant | Local:44 | lem:even-adapted-character-model
L792 | variant | Local:45 | lem:adapted-character-parametrization
L809 | proved | Local:46 | thm:general-automorphic-factors
L923 | proved | Local:47 | lem:norm-pullback-local-constants
L962 | variant | Local:48 | thm:unramified-cubic-pairing
L1013 | variant | Local:49 | lem:cubic-quadratic-constants
L1061 | proved | Local:50 | lem:cubic-stationary-sum
L1141 | proved | Local:51 | prop:sep-normal-form
L1168 | variant | Local:52 | thm:sep-deep
L1235 | variant | Fourier:599 | lem:full-Witt-quadratic-depth
L1275 | variant | Fourier:600 | prop:near-embedding-full-type
L1358 | variant | Fourier:601 | lem:Fourier-basic-properties
L1373 | proved | Fourier:602 | prop:critical-normalization
L1445 | proved | Fourier:603 | lem:Fourier-invariant-multiplicativity
L1490 | variant | Fourier:604 | lem:rank-one-extension-traces
L1548 | variant | Fourier:605 | lem:Fourier-cohomology-evaluation
L1580 | variant | Fourier:606 | prop:unified-rank-one-bridge
L1659 | variant | Fourier:607 | lem:unified-polynomial-ratio
L1758 | variant | Fourier:608 | thm:unified-finite-extension-fourier
L1806 | variant | Fourier:609 | lem:Fourier-induction-compatibility
L1853 | variant | Fourier:610 | thm:unified-cubic-epsilon-bridge
L1873 | proved | Fourier:611 | lem:unified-affine-detection
L1882 | proved | Fourier:612 | lem:tame-symbol-line
L1893 | proved | Fourier:613 | lem:character-evaluation-family
L1936 | variant | Fourier:614 | prop:cubic-deformation
L1983 | variant | Fourier:615 | prop:Fourier-determinant-families
L2066 | variant | Fourier:616 | thm:unified-large-conductor-comparison
L2127 | variant | Fourier:617 | lem:Fourier-component-maps
L2149 | variant | Fourier:618 | prop:quartic-component-comparison
L2208 | proved | Fourier:619 | lem:component-equivariance
L2238 | variant | Fourier:620 | prop:conceptual-tame-compatibility
L2390 | proved | Fourier:621 | lem:odd-closure-induction-constant
L2412 | proved | Fourier:622 | lem:matrix-factor-tame-transfer
L2426 | variant | Fourier:623 | thm:equal-characteristic-comparison
L2489 | proved | Mixed:676 | thm:mixed-strict
L2501 | proved | Mixed:677 | lem:cubic-different-norm
L2511 | proved | Mixed:678 | lem:correction-character-properties
L2571 | proved | Mixed:679 | lem:formal-cubic-residue
L2607 | proved | Mixed:680 | lem:normalized-cubic-stationary
L2670 | variant | Mixed:681 | lem:strict-kappa-stability
L2706 | proved | Mixed:682 | lem:strict-normalization
L2765 | variant | Mixed:683 | lem:minimal-cubic-derivative
L2775 | variant | Mixed:684 | prop:mixed-depressed
L2837 | proved | Mixed:685 | thm:mixed-boundary
L2865 | variant | Mixed:686 | lem:boundary-field-correction
L2935 | variant | Mixed:687 | lem:boundary-initial-character
L3014 | variant | Mixed:688 | prop:boundary-normalized-character
L3116 | proved | Mixed:689 | lem:boundary-full-character
L3202 | variant | Mixed:690 | lem:cyclic-equality-high
L3278 | variant | Mixed:691 | lem:cyclic-equality-character
L3313 | variant | Mixed:692 | prop:boundary-quartic-frobenius
L3364 | variant | Mixed:693 | prop:source-self-twist-bound
L3457 | variant | Mixed:694 | lem:boundary-tame-splitting
L3495 | proved | Mixed:695 | lem:boundary-norm-pullback
L3536 | variant | Mixed:696 | prop:tame-base-self-twists
L3591 | variant | Mixed:697 | lem:linear-Galois-invariance
L3628 | variant | Mixed:698 | thm:boundary-tame-descent
L3709 | variant | Mixed:699 | rem:boundary-primitivity
L3725 | variant | Mixed:700 | thm:mixed-all-minimal
L3736 | remark | Mixed:701 | rem:mixed-equal-close-fields
L3745 | variant | Global:254 | thm:supercuspidal-correspondence
L3773 | proved | Global:255 | lem:Iwahori-fixed-conductor
L3810 | variant | Global:256 | prop:automorphic-normalized-count
L3857 | variant | Global:257 | prop:Weil-normalized-count
L3895 | proved | Global:258 | prop:prime-Swan-correspondence
L3903 | proved | Global:259 | lem:automorphic-conductor-lowering
L3914 | variant | Global:260 | lem:Weil-conductor-lowering
L4000 | variant | Global:261 | lem:WD-block-decomposition
L4036 | proved | Global:262 | prop:small-rank-inputs
L4072 | cited | Global:263 | prop:Langlands-quotients
L4080 | proved | Global:264 | thm:full-GL3-correspondence
L4130 | remark | Global:265 | Nonsupercuspidal parameters in dimension three
L4161 | cited | Global:266 | lem:close-fields-Weil-transport
L4172 | proved | Global:267 | lem:finite-automorphic-transport
L4230 | proved | Global:268 | prop:close-fields-comparison

## Equation index

TeX line | equation label | relevant audit row
L70 | eq:combined-matching | L77
L186 | eq:epsilon-exponent | L199
L201 | eq:determinant-induction | L199
L205 | eq:induction | L199
L214 | eq:epsilon-duality | L199
L231 | eq:DH-positive-break | L229
L299 | eq:rank-one-finite-sum | L297
L321 | eq:rank-one-tame | L308
L426 | eq:GJ | L3773
L600 | eq:general-type-groups | L599
L748 | eq:general-even-character-model | L745
L801 | eq:general-twist-linearizer | L792
L811 | eq:general-automorphic-core | L809
L825 | eq:general-automorphic-scalar | L809
L853 | eq:general-GJ-central-value | L809
L863 | eq:general-odd-stationary-factor | L809
L931 | eq:conceptual-matrix-factor | L923
L940 | eq:boundary-18-5 | L923
L970 | eq:unram-all-twists | L962
L1009 | eq:sep-residue-data | L1013
L1029 | eq:sep-low-gauss-match | L1013
L1078 | eq:strict-norm-dual | L1061
L1083 | eq:cubic-stationary-sum | L1061
L1145 | eq:sep-normal-form | L1141
L1170 | eq:sep-deep-quadratic | L1168
L1230 | eq:Witt-differential | L1235
L1293 | eq:near-embedding-matrix-bounds | L1275
L1305 | eq:connection-residue-identity | L1275
L1352 | eq:Fourier-construction | L1358
L1435 | eq:unified-two-functionals | L1445
L1550 | eq:unified-minus-one-evaluation | L1548
L1583 | eq:unified-rank-one-coordinate | L1580
L1661 | eq:unified-polynomial-ratio | L1659
L1683 | eq:fourier-polynomial-scalar | L1659
L1808 | eq:unified-induction-compatibility | L1806
L1938 | eq:unified-generic-adaptedness | L1936
L1943 | eq:unified-generic-induction | L1936
L1951 | eq:unified-exact-residual-vector | L1936
L2017 | eq:unified-second-family | L1983
L2030 | eq:unified-second-stationary-phase | L1983
L2129 | eq:arithmetic-component-maps | L2127
L2157 | eq:quartic-centering-general | L2149
L2456 | eq:degree-thirteen-constants | L2426
L2503 | eq:mixed-different-bound | L2501
L2513 | eq:finite-character-precision | L2511
L2517 | eq:strict-additive-jets | L2511
L2522 | eq:finite-character-series | L2511
L2533 | eq:strict-kappa | L2511
L2622 | eq:strict-residue-goal | L2607
L2708 | eq:strict-normalized-character | L2706
L2767 | eq:minimal-cubic-derivative | L2765
L2777 | eq:mixed-depressed-equation | L2775
L2789 | eq:mixed-depressed-norm | L2775
L2847 | eq:boundary-quartic | L2837
L2871 | eq:boundary-3-6 | L2865
L2943 | eq:boundary-4-3 | L2935
L2975 | eq:boundary-4-4 | L2935
L2981 | eq:boundary-5-1 | L2935
L2986 | eq:boundary-5-2 | L2935
L3025 | eq:boundary-6-1 | L3014
L3028 | eq:boundary-6-7 | L3014
L3045 | eq:boundary-6-2 | L3014
L3118 | eq:boundary-7-1 | L3116
L3126 | eq:boundary-7-2 | L3116
L3280 | eq:cyclic-second-quotient | L3278
L3367 | eq:boundary-15-2 | L3364
L3415 | eq:boundary-15-7 | L3364
L3424 | eq:self-twist-quadratic-norm | L3364
L3499 | eq:boundary-16-8 | L3495
L3664 | eq:boundary-18-7 | L3628
L4002 | eq:WD-block-decomposition | L4000
L4024 | eq:WD-standard-factors | L4080
L4090 | eq:full-WD-assignment | L4080

A label can denote a definition, a normalization, a cited input, or an
intermediate identity. These cross-references are navigation aids. They do
not count equations as additional theorems. The row checks below verify
names and dependencies. The comparison of mathematical content is manual.
-/

/-!
# Manuscript and external-input checks

The declaration lists follow the rows in the four audit files. Two checks run
during elaboration. Every imported project axiom must have a live source
entry. Each indexed declaration must exist and its transitive axioms must
belong to that list or to the three ordinary Lean foundations. Coverage
of the mathematical statements is a separate comparison with the TeX.
-/

open Lean
namespace GL3LLC.ManuscriptAudit

open GL3LLC.CitedInputSources

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let sources : Array (Name × SourceCitation) := #[
    (``GL3LLC.AffineEtale.chebotarev, openChebotarev),
    (``GL3LLC.AffineEtale.generic_surjective, etaleGeneric),
    (``GL3LLC.AffineEtale.path_exists, etalePaths),
    (``GL3LLC.ClassicalArtinLocalConstants.continuous_reciprocity_pullback, classicalArtinInduction),
    (``GL3LLC.ClassicalArtinLocalConstants.langlandsFiniteReciprocity, classicalArtinInduction),
    (``GL3LLC.ClassicalArtinLocalConstants.rootNumber, classicalArtinInduction),
    (``GL3LLC.ClassicalArtinLocalConstants.rootNumber_dual, finiteDuality),
    (``GL3LLC.ClassicalArtinLocalConstants.rootNumber_induction_equal_dim, classicalArtinInduction),
    (``GL3LLC.ClassicalArtinLocalConstants.rootNumber_iso, classicalArtinInduction),
    (``GL3LLC.ClassicalArtinLocalConstants.rootNumber_line, classicalArtinInduction),
    (``GL3LLC.ClassicalArtinLocalConstants.rootNumber_sum, classicalArtinInduction),
    (``GL3LLC.ClassicalFiniteReciprocity.reciprocityCharacter_conjugation, classicalArtinInduction),
    (``GL3LLC.ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter, classicalArtinInduction),
    (``GL3LLC.ClassicalFroehlichQueyrut.deltaFinite_eq_character_trace_zero, froehlichQueyrut),
    (``GL3LLC.ClassicalInductionTransport.indRep_reindex, classicalThreePointRepresentations),
    (``GL3LLC.ClassicalInductionTransport.ind_trivial_of_stabilizer, classicalThreePointRepresentations),
    (``GL3LLC.ClassicalIntertwining.admissible, fixedSpace),
    (``GL3LLC.ClassicalIntertwining.compact_induction, minimalCharacters),
    (``GL3LLC.ClassicalIntertwining.minimal_intertwining, minimalCharacters),
    (``GL3LLC.ClassicalIntertwining.type_space, minimalCharacters),
    (``GL3LLC.ClassicalIntertwining.vector_compact_induction, vectorInduction),
    (``GL3LLC.ClassicalQuadraticNormCharacter.exists_quadraticNormCharacter, quadraticNormCharacter),
    (``GL3LLC.ClassicalThreePointRepresentations.three_point_representation_decomposition, classicalThreePointRepresentations),
    (``GL3LLC.CloseFields.WeilTransport.deligne_quotient, weilQuotient),
    (``GL3LLC.CloseFields.approximation, closeWeil),
    (``GL3LLC.CloseFields.deligne, closeWeil),
    (``GL3LLC.CloseFields.kazhdan, closeAuto),
    (``GL3LLC.CubicParameter.ClassicalAdjustment.adapted, parameterAdjustment),
    (``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic, parameterAdjustment),
    (``GL3LLC.CubicParameter.ClassicalAdjustment.same_set, twistConjugacy),
    (``GL3LLC.CubicParameter.ClassicalAdjustment.twist_conjugacy, twistConjugacy),
    (``GL3LLC.CubicParameter.ClassicalAdjustment.vary, strictPerturbation),
    (``GL3LLC.DeligneHenniart.congruence_irreducible, deligneHenniart),
    (``GL3LLC.DeligneHenniart.irreducible_line, deligneHenniart),
    (``GL3LLC.DeligneHenniart.permutation_line, deligneHenniart),
    (``GL3LLC.DeligneHenniart.tame_tensor, deligneHenniart),
    (``GL3LLC.DeligneHenniart.variation_line, deligneHenniart),
    (``GL3LLC.Fourier.Component.Classical.adjunction, chartAdjunction),
    (``GL3LLC.Fourier.Component.Classical.affineLine, affineComponents),
    (``GL3LLC.Fourier.Component.Classical.affine_top, affineComponents),
    (``GL3LLC.Fourier.Component.Classical.affine_zero, affineComponents),
    (``GL3LLC.Fourier.Component.Classical.boundary, affineComponents),
    (``GL3LLC.Fourier.Component.Classical.direct_sum, sheetTransport),
    (``GL3LLC.Fourier.Component.Classical.duality, affineComponents),
    (``GL3LLC.Fourier.Component.Classical.empty_support, chartAdjunction),
    (``GL3LLC.Fourier.Component.Classical.extend_natural, chartAdjunction),
    (``GL3LLC.Fourier.Component.Classical.factors, sheetTransport),
    (``GL3LLC.Fourier.Component.Classical.finite_projection, sourceProjection),
    (``GL3LLC.Fourier.Component.Classical.gos, affineComponents),
    (``GL3LLC.Fourier.Component.Classical.nearby, sourceProjection),
    (``GL3LLC.Fourier.Component.Classical.summand_natural, sheetTransport),
    (``GL3LLC.Fourier.Component.Classical.transport, sheetTransport),
    (``GL3LLC.Fourier.Component.Classical.window, chartAdjunction),
    (``GL3LLC.Fourier.Geometry.Classical.coeff, relativeFourier),
    (``GL3LLC.Fourier.Geometry.Classical.compact, relativeFourier),
    (``GL3LLC.Fourier.Geometry.Classical.compact_lisse, relativeFourier),
    (``GL3LLC.Fourier.Geometry.Classical.finite_image, torusSource),
    (``GL3LLC.Fourier.Geometry.Classical.generic_inertia, boundaryInertia),
    (``GL3LLC.Fourier.Geometry.Classical.katz, torusSource),
    (``GL3LLC.Fourier.Geometry.Classical.purity, boundaryPurity),
    (``GL3LLC.Fourier.Geometry.Classical.regular_origin, stationaryGerms),
    (``GL3LLC.Fourier.Geometry.Classical.restrict_zero, relativeRestriction),
    (``GL3LLC.Fourier.Geometry.Classical.stationary, stationaryGerms),
    (``GL3LLC.Fourier.Geometry.Classical.trait, boundaryPurity),
    (``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.Hc, finiteCoefficientStalks),
    (``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.above_curve, finiteCoefficientStalks),
    (``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.perfect, finiteCoefficientStalks),
    (``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.sections, finiteCoefficientStalks),
    (``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.support, finiteCoefficientStalks),
    (``GL3LLC.Fourier.Geometry.CoefficientStalk.SGA.top, finiteCoefficientStalks),
    (``GL3LLC.Fourier.Geometry.CoefficientStalk.stable_lattice, finiteCoefficientLattice),
    (``GL3LLC.Fourier.Invariants.Classical.constant_twist, exactFourierStalk),
    (``GL3LLC.Fourier.Invariants.Classical.exact_stalk, exactFourierStalk),
    (``GL3LLC.Fourier.Invariants.Classical.rank, exactFourierStalk),
    (``GL3LLC.Fourier.Invariants.epsilon_exact, exactWeilConstants),
    (``GL3LLC.Fourier.Laumon.cycles, localFourier),
    (``GL3LLC.Fourier.Laumon.cycles_det, fourierDeterminant),
    (``GL3LLC.Fourier.Laumon.cycles_equivalence, localFourier),
    (``GL3LLC.Fourier.Laumon.cycles_monodromy, localMonodromy),
    (``GL3LLC.Fourier.Laumon.cycles_rank_zero, fourierDeterminant),
    (``GL3LLC.Fourier.Laumon.geometric_equivalence, inverseFourier),
    (``GL3LLC.Fourier.Laumon.inverseCycles, inverseFourier),
    (``GL3LLC.Fourier.Laumon.inverse_equivalence, inverseFourier),
    (``GL3LLC.Fourier.Laumon.inverse_monodromy, inverseFourier),
    (``GL3LLC.Fourier.LinearFamily.Classical.lisse_germ, fourierLisseGerm),
    (``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak, polynomialCohomology),
    (``GL3LLC.Fourier.PolynomialStalk.Classical.asBreak_eq, polynomialCohomology),
    (``GL3LLC.Fourier.PolynomialStalk.Classical.compact, polynomialCohomology),
    (``GL3LLC.Fourier.PolynomialStalk.Classical.euler, polynomialEuler),
    (``GL3LLC.Fourier.PolynomialStalk.Classical.gos, polynomialCohomology),
    (``GL3LLC.Fourier.PolynomialStalk.Classical.vanish, polynomialCohomology),
    (``GL3LLC.Fourier.RelativeBasis.Classical.generic_rank, formalBoundaryRank),
    (``GL3LLC.Fourier.RelativeBasis.Classical.purity, formalBoundaryExtension),
    (``GL3LLC.Fourier.RelativeBasis.Classical.trait, formalBoundaryExtension),
    (``GL3LLC.Fourier.Stationary.Geometric.branch, finiteStationaryPhase),
    (``GL3LLC.Fourier.Stationary.Geometric.descent, stationaryDescent),
    (``GL3LLC.Fourier.Stationary.Geometric.generic, finiteStationaryPhase),
    (``GL3LLC.Fourier.Stationary.Geometric.localization, finiteStationaryPhase),
    (``GL3LLC.Fourier.Stationary.Geometric.stationary, finiteStationaryPhase),
    (``GL3LLC.Fourier.Stationary.Residue.cycles_orbit, residueDirectImage),
    (``GL3LLC.Fourier.Stationary.Residue.epsilon_zero, residueDirectImage),
    (``GL3LLC.Fourier.Stationary.Residue.fixed_orbit, residueDirectImage),
    (``GL3LLC.Fourier.Stationary.Residue.push, residueDirectImage),
    (``GL3LLC.Fourier.Stationary.Tower.coordinates, stationaryTower),
    (``GL3LLC.Fourier.Stationary.Tower.transitivity, stationaryTower),
    (``GL3LLC.Fourier.Stationary.brauer_zero, virtualBrauer),
    (``GL3LLC.Fourier.abbes_saito, stationaryAtInfinity),
    (``GL3LLC.Fourier.bh_induction, tameFourierInduction),
    (``GL3LLC.Fourier.bh_iso, tameOrbitInduction),
    (``GL3LLC.Fourier.bh_surjective, tameOrbitInduction),
    (``GL3LLC.Fourier.hasseDavenportLift, gaussLift),
    (``GL3LLC.Full.GeneralBlocks.uncentered_blocks, generalBlocks),
    (``GL3LLC.Full.IrrClass.admissible, langlandsQuotients),
    (``GL3LLC.Full.IrrClass.standardEpsilon, langlandsFactors),
    (``GL3LLC.Full.IrrClass.standardL, langlandsFactors),
    (``GL3LLC.Full.artin_lines, artinSums),
    (``GL3LLC.Full.artin_sum, artinSums),
    (``GL3LLC.Full.block_theorem, weilBlocks),
    (``GL3LLC.Full.classification, langlandsQuotients),
    (``GL3LLC.Full.jacquet, langlandsFactors),
    (``GL3LLC.Full.principal_duality, principalDuality),
    (``GL3LLC.GeneralIwahori.conductor, arbitraryRankGJ),
    (``GL3LLC.GeneralIwahori.functional_equation, arbitraryRankGJ),
    (``GL3LLC.GodementJacquet.central, godementJacquet),
    (``GL3LLC.GodementJacquet.epsilon_iso, standardClassFactors),
    (``GL3LLC.GodementJacquet.functional_equation, godementJacquet),
    (``GL3LLC.GodementJacquet.local_converse, localConverse),
    (``GL3LLC.LocalWeil.ClassicalRefinement.congruence, refinement),
    (``GL3LLC.LocalWeil.ClassicalRefinement.exists_class, refinement),
    (``GL3LLC.LocalWeil.ClassicalRefinement.restrict_class, refinement),
    (``GL3LLC.LocalWeil.artinConductor, weilFactors),
    (``GL3LLC.LocalWeil.central, weilFactors),
    (``GL3LLC.LocalWeil.central_additive_scale, centralScale),
    (``GL3LLC.LocalWeil.central_finite, weilFactors),
    (``GL3LLC.LocalWeil.central_unramified, weilFactors),
    (``GL3LLC.LocalWeil.epsilon_iso, weilFactors),
    (``GL3LLC.LocalWeil.finite_reciprocity, weilReciprocity),
    (``GL3LLC.LocalWeil.frobenius_degree, weilInertia),
    (``GL3LLC.LocalWeil.inclusion_exists, weilReciprocity),
    (``GL3LLC.LocalWeil.last_jump, upperBreak),
    (``GL3LLC.LocalWeil.line_induction, weilFactors),
    (``GL3LLC.LocalWeil.open_normal_field, openNormalField),
    (``GL3LLC.LocalWeil.projection_surjective, weilReciprocity),
    (``GL3LLC.LocalWeil.recMap, weilReciprocity),
    (``GL3LLC.LocalWeil.recMap_conjugation, weilReciprocity),
    (``GL3LLC.LocalWeil.recMap_inclusion, weilReciprocity),
    (``GL3LLC.LocalWeil.recMap_transfer, weilReciprocity),
    (``GL3LLC.LocalWeil.reciprocity, weilReciprocity),
    (``GL3LLC.LocalWeil.tame_quotient, weilInertia),
    (``GL3LLC.LocalWeil.vector_induction, weilFactors),
    (``GL3LLC.LocalWeil.wild_projection, weilInertia),
    (``GL3LLC.ManuscriptLocalAudit.DH81.artin_lower, generalVariation),
    (``GL3LLC.ManuscriptLocalAudit.DH81.line, wildLineVariation),
    (``GL3LLC.ManuscriptLocalAudit.DH81.variation, generalVariation),
    (``GL3LLC.ManuscriptLocalAudit.inverse_formula, inverseArtin),
    (``GL3LLC.RankThree.Auto.central_scale, centralScale),
    (``GL3LLC.RankThree.AutoClass.standardL, standardClassFactors),
    (``GL3LLC.RankThree.AutoClass.standardL_eq_one, standardClassFactors),
    (``GL3LLC.RankThree.BH.correspondence, essentiallyTame),
    (``GL3LLC.RankThree.BH.epsilon, essentiallyTame),
    (``GL3LLC.RankThree.BH.induction_irreducible, essentiallyTame),
    (``GL3LLC.RankThree.BH.induction_parametrization, essentiallyTame),
    (``GL3LLC.RankThree.BH.naive, essentiallyTame),
    (``GL3LLC.RankThree.BH.naive_scalar, essentiallyTame),
    (``GL3LLC.RankThree.BH.rectifier, essentiallyTame),
    (``GL3LLC.RankThree.BH.scalar, essentiallyTame),
    (``GL3LLC.RankThree.BH.twist, essentiallyTame),
    (``GL3LLC.RankThree.Division.exponent, divisionComparison),
    (``GL3LLC.RankThree.Division.jacquet_langlands, divisionComparison),
    (``GL3LLC.RankThree.Division.koch, divisionComparison),
    (``GL3LLC.RankThree.division_exists, divisionComparison),
    (``GL3LLC.RankTwo.AutoClass.standardEpsilon, rankTwoInput),
    (``GL3LLC.RankTwo.AutoClass.standardL, rankTwoInput),
    (``GL3LLC.RankTwo.bushnell_henniart, rankTwoInput),
    (``GL3LLC.Section17ClassicalDepth.depth, section17ClassicalDepth),
    (``GL3LLC.Section17ClassicalDepth.depth_le_of_iwahori_fixed, section17ClassicalDepth),
    (``GL3LLC.Section17ClassicalDepth.swanConductor, section17ClassicalDepth),
    (``GL3LLC.Section17ClassicalDepth.swan_eq_three_mul_depth, section17ClassicalDepth),
    (``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data, section17ClassicalSimpleTypes),
    (``GL3LLC.WittPolar.artinSchreierWitt, wittReciprocity),
    (``GL3LLC.WittPolar.explicit_residue, wittReciprocity),
    (``GL3LLC.WittPolar.ghost_residue, wittReciprocity),
    (``GL3LLC.teichmuller_add_error_mem_lattice_three, trustedDVR),
    (``GL3LLC.truncated_teichmuller_uniformizer_equiv_three, trustedDVR)]
  let mut permitted : NameSet := {}
  for (name, item) in sources do
    unless registry.any (fun x => x.leanDeclaration == item.leanDeclaration) &&
        !item.manuscriptLocation.isEmpty && !item.literatureLocation.isEmpty && !item.role.isEmpty do
      throwError "Missing reference for {name}"
    unless (env.find? name).any (·.isAxiom) do
      throwError "Obsolete external input {name}"
    if permitted.contains name then throwError "Repeated reference for {name}"
    permitted := permitted.insert name
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`GL3LLC).isPrefixOf mod do continue
    for c in data.constants do
      if c.isAxiom && !c.name.isInternal && !permitted.contains c.name then
        throwError "Unregistered project axiom {c.name} in {mod}"
  let rows : Array (Nat × Array Name) := #[
    (77, #[``GL3LLC.RankThree.supercuspidal,
      ``GL3LLC.RankThree.Correspondence,
      ``GL3LLC.RankThree.Match,
      ``GL3LLC.RankThree.StandardMatch,
      ``GL3LLC.RankThree.additive_independence,
      ``GL3LLC.RankThree.Correspondence.twisted_factors]),
    (199, #[``GL3LLC.LocalWeil.determinant_induced,
      ``GL3LLC.LocalWeil.epsilon_vector_induced,
      ``GL3LLC.ManuscriptLocalAudit.trace_different,
      ``GL3LLC.ManuscriptLocalAudit.artin_vector_induced,
      ``GL3LLC.Full.artin_sum,
      ``GL3LLC.ManuscriptLocalAudit.virtual_induction,
      ``GL3LLC.ManuscriptLocalAudit.duality,
      ``GL3LLC.LocalWeil.lineEpsilon_one_half,
      ``GL3LLC.ManuscriptLocalAudit.epsilon_exponent,
      ``GL3LLC.RankThree.AutoClass.epsilon_normalized]),
    (229, #[``GL3LLC.ManuscriptLocalAudit.DH81.variation,
      ``GL3LLC.ManuscriptLocalAudit.determinant_one,
      ``GL3LLC.DeligneHenniart.exists_coefficient,
      ``GL3LLC.ManuscriptLocalAudit.DH81.line,
      ``GL3LLC.ManuscriptLocalAudit.line_twist]),
    (249, #[``GL3LLC.ManuscriptLocalAudit.refined_swan,
      ``GL3LLC.ManuscriptLocalAudit.inverse_order,
      ``GL3LLC.ManuscriptLocalAudit.inverse_unique,
      ``GL3LLC.ManuscriptLocalAudit.inverse_tame,
      ``GL3LLC.ManuscriptLocalAudit.inverse_tame_restriction]),
    (274, #[``GL3LLC.LocalWeil.single_break,
      ``GL3LLC.LocalWeil.determinant_swan_le,
      ``GL3LLC.LocalWeil.distinct_break_twist,
      ``GL3LLC.RankThree.Match.twist]),
    (289, #[``GL3LLC.GodementJacquet.local_converse,
      ``GL3LLC.ManuscriptLocalAudit.local_converse]),
    (297, #[``GL3LLC.Fourier.rank_one_finite_formula,
      ``GL3LLC.Fourier.finiteGaussSum_norm_sq]),
    (308, #[``GL3LLC.DeligneHenniart.exists_coefficient,
      ``GL3LLC.StationaryEvenLocalConstant.deltaFinite_eq_linearizer_even,
      ``GL3LLC.ManuscriptLocalAudit.stationary_odd,
      ``GL3LLC.ManuscriptLocalAudit.inverse_line]),
    (341, #[``GL3LLC.CubicInductionConstant.langlandsConstant_eq_deltaFinite_det]),
    (363, #[``GL3LLC.ManuscriptLocalAudit.cubic_inverse_order,
      ``GL3LLC.ManuscriptLocalAudit.galois_epsilon_congruence]),
    (390, #[``GL3LLC.ManuscriptLocalAudit.g_fourth,
      ``GL3LLC.CubicSourceUnits.quasiChar_pow,
      ``GL3LLC.ManuscriptLocalAudit.cubic_source_congruence]),
    (400, #[``GL3LLC.ManuscriptLocalAudit.wild_fixes,
      ``GL3LLC.ManuscriptLocalAudit.tame_induction_formula,
      ``GL3LLC.ManuscriptLocalAudit.tame_restriction,
      ``GL3LLC.ManuscriptLocalAudit.lambda_fourth]),
    (435, #[``GL3LLC.LocalWeil.irreducible_inertia,
      ``GL3LLC.LocalWeil.no_unramified_self_twist,
      ``GL3LLC.LocalWeil.irreducible_wild_of_inertia,
      ``GL3LLC.LocalWeil.exists_finite_unramified_twist,
      ``GL3LLC.LocalWeil.finite_image_of_finite_determinant]),
    (457, #[``GL3LLC.SelfTwist.pow_finrank,
      ``GL3LLC.SelfTwist.card_le,
      ``GL3LLC.SelfTwist.basis,
      ``GL3LLC.SelfTwist.exists_nondegenerate_pairing]),
    (486, #[``GL3LLC.DeterminantDescent.exists_unique,
      ``GL3LLC.DeterminantDescent.descent,
      ``GL3LLC.LocalWeil.determinant_descent]),
    (526, #[``GL3LLC.RankThree.Admissible,
      ``GL3LLC.RankThree.pairWeilEquiv,
      ``GL3LLC.RankThree.pairAutoEquiv,
      ``GL3LLC.RankThree.BH.naive_scalar]),
    (545, #[``GL3LLC.RankThree.AutoClass.tame,
      ``GL3LLC.RankThree.WeilClass.tame,
      ``GL3LLC.RankThree.prime_to_three_supercuspidal,
      ``GL3LLC.RankThree.Pair.rectifier,
      ``GL3LLC.RankThree.Correspondence.rectified_pair,
      ``GL3LLC.RankThree.StandardMatch.change,
      ``GL3LLC.RankThree.standardL_twist]),
    (599, #[``GL3LLC.ClassicalIntertwining.minimal_intertwining,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.AutomorphicCubic.mem_simple_iff,
      ``GL3LLC.AutomorphicCubic.even_type_line]),
    (618, #[``GL3LLC.Section17ClassicalSimpleTypes.exists_simple_type_data,
      ``GL3LLC.ClassicalIntertwining.type_space,
      ``GL3LLC.ClassicalIntertwining.compact_induction,
      ``GL3LLC.AutomorphicCubic.adapted_supercuspidal,
      ``GL3LLC.AutomorphicCubic.central_character]),
    (631, #[``GL3LLC.CubicParameter.exists_simple,
      ``GL3LLC.CubicParameter.swan_iff,
      ``GL3LLC.CubicParameter.minimal_cubic_types,
      ``GL3LLC.AutomorphicCubic.adapted_dimension,
      ``GL3LLC.ManuscriptLocalAudit.simple_dimension,
      ``GL3LLC.AutomorphicCubic.adapted_exists_fixed]),
    (657, #[``GL3LLC.LocalWeil.irreducible_induced_iff,
      ``GL3LLC.LocalWeil.induced_iso_iff_of_galois,
      ``GL3LLC.ManuscriptLocalAudit.cubic_different,
      ``GL3LLC.ManuscriptLocalAudit.cubic_induction]),
    (676, #[``GL3LLC.ManuscriptLocalAudit.primitive_rank_one,
      ``GL3LLC.LocalWeil.wild_cyclic_conductor]),
    (745, #[``GL3LLC.InvariantCubicPlane.existsUnique_invariant_line,
      ``GL3LLC.InvariantCubicPlane.lagrangian,
      ``GL3LLC.IwahoriQuadraticCharacter.phase_mul,
      ``GL3LLC.IwahoriQuadraticCharacter.nondegenerate,
      ``GL3LLC.PlaneEigenvector.occurs,
      ``GL3LLC.AutomorphicCubic.even_type_line]),
    (792, #[``GL3LLC.CubicParameter.ClassicalAdjustment.adapted,
      ``GL3LLC.AutomorphicCubic.simple_restriction,
      ``GL3LLC.AutomorphicCubic.adapted_exhaustion,
      ``GL3LLC.AutomorphicCubic.exists_induction_of_agrees,
      ``GL3LLC.AutomorphicCubic.unique_field_character,
      ``GL3LLC.AutomorphicCubic.central_character]),
    (809, #[``GL3LLC.IwahoriDeterminantPhase.exists_twistCoefficient,
      ``GL3LLC.AutomorphicCubic.shift_order,
      ``GL3LLC.AutomorphicCubic.automorphic_factors,
      ``GL3LLC.AutomorphicCubic.all_automorphic_twists,
      ``GL3LLC.AutomorphicCubic.center_eq,
      ``GL3LLC.IwahoriVolume.volume,
      ``GL3LLC.AutomorphicCubic.odd_value,
      ``GL3LLC.AutomorphicCubic.normalized_core_sum,
      ``GL3LLC.AutomorphicScalarSum.linear_cube]),
    (923, #[``GL3LLC.NormPullbackConstants.norm_trace_baseChange,
      ``GL3LLC.NormPullbackConstants.norm_trace_power,
      ``GL3LLC.NormPullbackConstants.conceptual,
      ``GL3LLC.NormPullbackConstants.epsilon_half]),
    (962, #[``GL3LLC.LocalWeil.unramified_orbit,
      ``GL3LLC.RankThree.weilEquiv,
      ``GL3LLC.RankThree.autoEquiv,
      ``GL3LLC.LocalWeil.unramified_rectifier,
      ``GL3LLC.RankThree.unramified_cubic_pairing,
      ``GL3LLC.RankThree.unramified_all_twists,
      ``GL3LLC.RankThree.unramified_graph]),
    (1013, #[``GL3LLC.CubicQuadraticGauss.G_eq_quadraticChar_mul,
      ``GL3LLC.CubicQuadraticGauss.G_one_sq,
      ``GL3LLC.CubicQuadraticGauss.G_div_two_cube,
      ``GL3LLC.CubicTraceImage.trace_lattice_eq,
      ``GL3LLC.StationaryLeadingTrace.character_teichmuller_uniformizer_neg_w,
      ``GL3LLC.CubicInductionConstant.langlandsConstant_table,
      ``GL3LLC.CubicInductionConstant.exists_langlandsConstant_gaussian]),
    (1061, #[``GL3LLC.CubicTwistLinearizer.exists_coefficient,
      ``GL3LLC.CubicWildDifferent.w_pos,
      ``GL3LLC.StationaryCubicManuscript.exists_cubic_stationary_sum_manuscript]),
    (1141, #[``GL3LLC.CubicParameter.ClassicalAdjustment.quadratic,
      ``GL3LLC.CubicParameter.deep_normal_form,
      ``GL3LLC.AutomorphicCubic.central_character]),
    (1168, #[``GL3LLC.CubicComparison.deep,
      ``GL3LLC.CubicComparison.Matches,
      ``GL3LLC.CubicWeil.deep_weil_formulas,
      ``GL3LLC.CubicDeepStationary.exists_deep_central_formulas]),
    (1235, #[``GL3LLC.WittDifferential.truncatedD_apply,
      ``GL3LLC.WittDifferential.truncatedD_add,
      ``GL3LLC.WittPolar.polar_decomposition,
      ``GL3LLC.WittPolar.quadratic_unit,
      ``GL3LLC.Fourier.laurentPsi_exp,
      ``GL3LLC.WittPolar.character_last]),
    (1275, #[``GL3LLC.LaurentEmbedding.Extension.matrix_ratio,
      ``GL3LLC.LaurentEmbedding.Extension.matrix_beta,
      ``GL3LLC.LaurentEmbedding.Frame.connection_residue,
      ``GL3LLC.LaurentEmbedding.Extension.adapted_change,
      ``GL3LLC.AutomorphicCubic.adapted_transfer]),
    (1358, #[``GL3LLC.Fourier.exists_tame_uniformizer,
      ``GL3LLC.Fourier.gamma,
      ``GL3LLC.Fourier.sigma,
      ``GL3LLC.Fourier.Q_geometric,
      ``GL3LLC.Fourier.gamma_swan,
      ``GL3LLC.Fourier.tame_induction,
      ``GL3LLC.Fourier.fourier_basic_properties,
      ``GL3LLC.Fourier.basic_properties]),
    (1373, #[``GL3LLC.WittPolar.residual,
      ``GL3LLC.LaurentEmbedding.Extension.critical_adapted,
      ``GL3LLC.Fourier.critical_parameter]),
    (1445, #[``GL3LLC.Fourier.Invariants.D,
      ``GL3LLC.Fourier.Invariants.Phi,
      ``GL3LLC.Fourier.Invariants.E,
      ``GL3LLC.Fourier.inertiaFixed_det,
      ``GL3LLC.Fourier.Invariants.multiplicativity]),
    (1490, #[``GL3LLC.Fourier.RayLine.extend,
      ``GL3LLC.Fourier.RayLine.germs,
      ``GL3LLC.Fourier.RayLine.pointCycle_exists,
      ``GL3LLC.Fourier.RayLine.point_trace,
      ``GL3LLC.Fourier.RayLine.principalFactor_val,
      ``GL3LLC.Fourier.RayLine.normalized_trace,
      ``GL3LLC.Fourier.cycleEquiv]),
    (1548, #[``GL3LLC.Fourier.LinearFamily.cohomology,
      ``GL3LLC.Fourier.RayLine.minus_one,
      ``GL3LLC.Fourier.Stationary.linear_stalk]),
    (1580, #[``GL3LLC.Fourier.PolynomialStalk.linear,
      ``GL3LLC.Fourier.numerical_line,
      ``GL3LLC.Fourier.Stationary.line_identity,
      ``GL3LLC.Fourier.Stationary.uniformizer_change]),
    (1659, #[``GL3LLC.Fourier.PolynomialStalk.polynomial,
      ``GL3LLC.Fourier.PolynomialStalk.ratio,
      ``GL3LLC.FourierNewton.polynomial_sum,
      ``GL3LLC.FourierNewton.G_ne_zero,
      ``GL3LLC.Fourier.Stationary.linear_stalk]),
    (1758, #[``GL3LLC.Fourier.Stationary.Place.rank_difference,
      ``GL3LLC.Fourier.Stationary.stationary_ratio,
      ``GL3LLC.Fourier.Stationary.polynomial_fourier,
      ``GL3LLC.Fourier.Stationary.formal_fourier]),
    (1806, #[``GL3LLC.Fourier.Stationary.total_compatibility,
      ``GL3LLC.Fourier.Stationary.Residue.compatibility,
      ``GL3LLC.Fourier.Stationary.induction_compatibility]),
    (1853, #[``GL3LLC.Fourier.Stationary.finite_identity,
      ``GL3LLC.Fourier.Stationary.determinant_epsilon,
      ``GL3LLC.Fourier.determinant_epsilon]),
    (1873, #[``GL3LLC.AffineEtale.detect,
      ``GL3LLC.AffineEtale.reductions_detect]),
    (1882, #[``GL3LLC.Fourier.RelativeBasis.tame_section,
      ``GL3LLC.Fourier.symbol_norm,
      ``GL3LLC.Fourier.Geometry.DetLine.symbol,
      ``GL3LLC.Fourier.RelativeBasis.compatible_evaluation]),
    (1893, #[``GL3LLC.Fourier.RelativeBasis.evaluation_hom,
      ``GL3LLC.Fourier.RelativeBasis.compatible_evaluation,
      ``GL3LLC.Fourier.RelativeBasis.evaluate_weil,
      ``GL3LLC.Fourier.RelativeBasis.value_jet]),
    (1936, #[``GL3LLC.Fourier.exists_deformation,
      ``GL3LLC.Fourier.Deformation.open_nonempty,
      ``GL3LLC.WittPolar.relative_residual,
      ``GL3LLC.WittPolar.deformed_characters,
      ``GL3LLC.LaurentEmbedding.Extension.deformed_type,
      ``GL3LLC.LaurentEmbedding.Extension.deformed_type_zero,
      ``GL3LLC.Fourier.deformed_induction_all_lengths,
      ``GL3LLC.Fourier.stationaryLine_eq]),
    (1983, #[``GL3LLC.Fourier.constant_family,
      ``GL3LLC.Fourier.Geometry.determinant_families,
      ``GL3LLC.Fourier.Geometry.first_stationary,
      ``GL3LLC.Fourier.Geometry.second_family,
      ``GL3LLC.Fourier.Geometry.second_output_spec,
      ``GL3LLC.Fourier.Geometry.reduce_preserves_swan,
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.first_relative,
      ``GL3LLC.Fourier.Geometry.CoefficientStalk.second_relative]),
    (2066, #[``GL3LLC.Fourier.unified_large_conductor_comparison,
      ``GL3LLC.Fourier.Deformation.match_by_evaluation,
      ``GL3LLC.Fourier.Deformation.match_of_reductions,
      ``GL3LLC.Fourier.automorphic_family,
      ``GL3LLC.Fourier.gauss_family]),
    (2127, #[``GL3LLC.Fourier.Component.open_composite,
      ``GL3LLC.Fourier.Component.open_disjoint,
      ``GL3LLC.Fourier.Component.composite,
      ``GL3LLC.Fourier.Component.affine_clean,
      ``GL3LLC.Fourier.Component.affine_dimension,
      ``GL3LLC.Fourier.Component.split_family]),
    (2149, #[``GL3LLC.Fourier.quartic_component_maps,
      ``GL3LLC.Fourier.Quartic.centering,
      ``GL3LLC.Fourier.Quartic.center_order,
      ``GL3LLC.Fourier.Quartic.scale_order,
      ``GL3LLC.Fourier.Quartic.OnSource.blowup_source]),
    (2208, #[``GL3LLC.Fourier.Component.equivariant,
      ``GL3LLC.Fourier.Component.intertwining,
      ``GL3LLC.Fourier.Component.comparison]),
    (2238, #[``GL3LLC.Fourier.exists_tame_adapted,
      ``GL3LLC.Fourier.TamePower.exists_square,
      ``GL3LLC.Fourier.TamePower.gamma_pull,
      ``GL3LLC.Fourier.tame_compatibility,
      ``GL3LLC.Fourier.normalized_tame_cover]),
    (2390, #[``GL3LLC.CubicInductionConstant.odd_closure,
      ``GL3LLC.OddGroupDual.not_equiv_dual,
      ``GL3LLC.OddGroupPairs.eval_perm]),
    (2412, #[``GL3LLC.Fourier.matrix_transfer,
      ``GL3LLC.Fourier.TamePower.trace_psi,
      ``GL3LLC.Fourier.TamePower.norm_parameter]),
    (2426, #[``GL3LLC.Fourier.equal_characteristic_comparison,
      ``GL3LLC.Fourier.tame_descent,
      ``GL3LLC.Fourier.TamePower.exists_odd_galois,
      ``GL3LLC.Fourier.TamePower.odd_closure_thirteen,
      ``GL3LLC.CubicInductionConstant.odd_closure,
      ``GL3LLC.Fourier.realizes_exists,
      ``GL3LLC.Fourier.coordinate_comparison]),
    (2489, #[``GL3LLC.CubicParameter.mixed_strict,
      ``GL3LLC.CubicParameter.ChosenCorrection,
      ``GL3LLC.CubicComparison.Matches]),
    (2501, #[``GL3LLC.CubicDifferent.cubic_different_norm_depth]),
    (2511, #[``GL3LLC.CubicParameter.exists_corrector_weak,
      ``GL3LLC.StrictCubicKappa.exists_uniform_correction,
      ``GL3LLC.StrictCubicKappa.Canonical,
      ``GL3LLC.StrictCubicKappa.Canonical.unique,
      ``GL3LLC.CorrectionJets.teichScaledCoefficient_three_unique,
      ``GL3LLC.CubicParameter.correction_jet_zero,
      ``GL3LLC.StationaryCanonicalCharacterNormalization.canonicalBaseJetAtRadius_zero_eq_one,
      ``GL3LLC.CubicParameter.correction_top_value,
      ``GL3LLC.CubicParameter.correction_conductor,
      ``GL3LLC.CubicParameter.correction_normalizations,
      ``GL3LLC.CubicParameter.correction_base_unit]),
    (2571, #[``GL3LLC.FormalResidue.formal_cubic_residue]),
    (2607, #[``GL3LLC.StationaryNormalizedCubicKappa.exists_normalized_cubic_stationary_phase_eq_actual_kappa,
      ``GL3LLC.StationaryZeroCoefficient.zero_coefficient_stationary_identity,
      ``GL3LLC.CubicParameter.boundary_stationary_phase]),
    (2670, #[``GL3LLC.CubicParameter.correction_stability_of_normalizes,
      ``GL3LLC.CubicParameter.correction_stability,
      ``GL3LLC.StrictLayerTransfer.transfer_sum,
      ``GL3LLC.CubicParameter.corrector_agreement]),
    (2706, #[``GL3LLC.CubicParameter.corrected_normal_form,
      ``GL3LLC.CubicParameter.strict_normal_form,
      ``GL3LLC.CubicParameter.model_scalar_action]),
    (2765, #[``GL3LLC.MinimalCubicDerivative.ord_derivative]),
    (2775, #[``GL3LLC.CubicParameter.mixed_depressed,
      ``GL3LLC.CubicParameter.pure_companion_not_adapted]),
    (2837, #[``GL3LLC.CubicParameter.mixed_boundary,
      ``GL3LLC.CubicParameter.boundary_weil_formulas,
      ``GL3LLC.CubicParameter.boundary_stationary_cancel,
      ``GL3LLC.LocalWeil.permuted_of_induced]),
    (2865, #[``GL3LLC.CubicParameter.boundary_original_conductor,
      ``GL3LLC.CubicParameter.boundary_parameter,
      ``GL3LLC.CubicParameter.normalize_change,
      ``GL3LLC.CubicParameter.boundary_derivative_residue,
      ``GL3LLC.CubicParameter.boundary_ratio_derivative,
      ``GL3LLC.CubicParameter.correction_top_value,
      ``GL3LLC.CubicParameter.boundary_norm_correction_value,
      ``GL3LLC.StrictBetaNormalization.principal_root,
      ``GL3LLC.Fourier.principal_pow_bijective]),
    (2935, #[``GL3LLC.CubicParameter.boundary_initial_character,
      ``GL3LLC.CubicParameter.BoundaryInduction,
      ``GL3LLC.CubicParameter.corrected_not_adapted,
      ``GL3LLC.BoundaryConstruction.boundaryQuartic_normalized_root,
      ``GL3LLC.BoundaryQuarticResidues.ratio,
      ``GL3LLC.BoundaryQuarticResidues.difference,
      ``GL3LLC.CubicParameter.boundary_cube_character]),
    (3014, #[``GL3LLC.CubicParameter.boundary_normalized_character,
      ``GL3LLC.CubicParameter.boundary_descent,
      ``GL3LLC.CubicParameter.boundary_different_stability,
      ``GL3LLC.CubicParameter.second_difference,
      ``GL3LLC.CubicParameter.boundary_norm_scalar,
      ``GL3LLC.CubicParameter.normalized_lift]),
    (3116, #[``GL3LLC.CubicParameter.boundary_full_character]),
    (3202, #[``GL3LLC.LocalWeil.cyclic_equality_high,
      ``GL3LLC.LocalWeil.high_twist_descent,
      ``GL3LLC.LocalWeil.restriction_square,
      ``GL3LLC.CubicParameter.high_automorphic_at,
      ``GL3LLC.CubicParameter.high_automorphic]),
    (3278, #[``GL3LLC.CyclicCubicQuotient.second_unramified,
      ``GL3LLC.CyclicCubicQuotient.second_uniformizer,
      ``GL3LLC.CyclicCubicQuotient.quotient_conductor,
      ``GL3LLC.CyclicCubicQuotient.quotient_cube,
      ``GL3LLC.LocalWeil.cyclic_nine]),
    (3313, #[``GL3LLC.BoundaryQuarticFrobenius.factorization,
      ``GL3LLC.BoundaryArtinSchreier.rootEquiv,
      ``GL3LLC.CubicParameter.cyclic_second_phase,
      ``GL3LLC.CubicParameter.boundary_quartic_frobenius]),
    (3364, #[``GL3LLC.CubicParameter.source_self_twist_bound,
      ``GL3LLC.CubicParameter.self_twist_unit_identity,
      ``GL3LLC.CubicParameter.self_twist_exact,
      ``GL3LLC.CubicParameter.self_twist_leading,
      ``GL3LLC.CubicParameter.depressed_norm_quadratic]),
    (3457, #[``GL3LLC.BoundaryOctic.boundary_tame_splitting,
      ``GL3LLC.BoundaryOcticPlane.projective,
      ``GL3LLC.BoundaryOcticPlane.base_projective,
      ``GL3LLC.BoundaryOcticPlane.planeAction_injective,
      ``GL3LLC.BoundaryOcticPairing.planeAction_det]),
    (3495, #[``GL3LLC.BoundaryCompositum.exists_compositum,
      ``GL3LLC.CubicParameter.boundary_norm_pullback,
      ``GL3LLC.BoundaryTraceResidue.trace_character,
      ``GL3LLC.BoundaryTraceNormalization.exists_normalized,
      ``GL3LLC.TameHighNorm.coefficient_bound,
      ``GL3LLC.BoundaryPrimedQuartic.primed_ratio,
      ``GL3LLC.CubicParameter.scale_match]),
    (3536, #[``GL3LLC.BoundaryTameBase.cyclic_twists,
      ``GL3LLC.BoundaryPrimedQuartic.primed_root_square,
      ``GL3LLC.BoundaryPrimedQuartic.primed_splits,
      ``GL3LLC.CubicParameter.matched_twist_digits,
      ``GL3LLC.CubicParameter.cyclic_match,
      ``GL3LLC.CubicParameter.boundary_galois,
      ``GL3LLC.CubicParameter.boundary_extension,
      ``GL3LLC.BoundaryProjectiveTwist.leading_form]),
    (3591, #[``GL3LLC.BoundaryTameBase.linear_invariance,
      ``GL3LLC.BoundaryTameBase.automorphic_invariant,
      ``GL3LLC.SelfTwist.exists_projective_twist,
      ``GL3LLC.BoundaryProjectiveTwist.pairing_invariant,
      ``GL3LLC.CubicComparison.projective_rigidity,
      ``GL3LLC.CubicParameter.boundary_extension,
      ``GL3LLC.LocalWeil.tame_extension_swan]),
    (3628, #[``GL3LLC.CubicParameter.tame_descent,
      ``GL3LLC.CubicParameter.norm_descent,
      ``GL3LLC.CubicParameter.primary_ratio,
      ``GL3LLC.TameQuadraticPullback.linearizes,
      ``GL3LLC.LocalWeil.restriction_fourth,
      ``GL3LLC.CubicParameter.match_class,
      ``GL3LLC.LocalWeil.descend_class]),
    (3709, #[``GL3LLC.BoundaryPrimitive.primitive,
      ``GL3LLC.BoundaryOcticPlane.base_projective,
      ``GL3LLC.SelfTwist.invariant_line_of_permuted,
      ``GL3LLC.BoundaryNoStableLine.plane_no_stable_line,
      ``GL3LLC.LocalWeil.permuted_of_induced]),
    (3725, #[``GL3LLC.CubicParameter.mixed_reduction,
      ``GL3LLC.CubicParameter.mixed_matching,
      ``GL3LLC.CubicParameter.mixed_all_minimal]),
    (3736, #[``GL3LLC.CloseFields.small_conductor_comparison,
      ``GL3LLC.CloseFields.Proximity.inverse_match,
      ``GL3LLC.RankThree.equal_positive]),
    (3745, #[``GL3LLC.RankThree.supercuspidal,
      ``GL3LLC.RankThree.equal_bounded,
      ``GL3LLC.RankThree.equal_positive,
      ``GL3LLC.RankThree.match_of_bounded_twists,
      ``GL3LLC.RankThree.correspondence_of_counts,
      ``GL3LLC.RankThree.Correspondence.equal_image,
      ``GL3LLC.RankThree.Correspondence.equal_untwist,
      ``GL3LLC.RankThree.Correspondence.mixed_minimal,
      ``GL3LLC.RankThree.Correspondence.mixed_untwist,
      ``GL3LLC.RankThree.Correspondence.unramified_cubic,
      ``GL3LLC.RankThree.Correspondence.rectified_pair,
      ``GL3LLC.RankThree.Correspondence.cubic_independent,
      ``GL3LLC.RankThree.Correspondence.untwist_independent]),
    (3773, #[``GL3LLC.GeneralIwahori.functional_equation,
      ``GL3LLC.GodementJacquet.functional_equation,
      ``GL3LLC.GeneralIwahori.fixed_bound,
      ``GL3LLC.GeneralIwahori.shift_unit,
      ``GL3LLC.GeneralIwahori.phase_equality]),
    (3810, #[``GL3LLC.IwahoriNormalizer.regularEquiv,
      ``GL3LLC.IwahoriNormalizer.regularInduction_iff,
      ``GL3LLC.IwahoriNormalizer.regular_mem_K,
      ``GL3LLC.IwahoriNormalizer.regular_dimension,
      ``GL3LLC.IwahoriNormalizer.automorphic_normalized_count]),
    (3857, #[``GL3LLC.RankThree.weil_normalized_count,
      ``GL3LLC.RankThree.mixed_normalizedWeil_count,
      ``GL3LLC.RankThree.equal_normalizedWeil_count,
      ``GL3LLC.Fourier.fourier_normalized_count]),
    (3895, #[``GL3LLC.RankThree.prime_correspondence,
      ``GL3LLC.RankThree.swan_slice_correspondence]),
    (3903, #[``GL3LLC.Section17AutomorphicLoweringActual.exists_prime_to_three_swan_twist,
      ``GL3LLC.RankThree.AutoClass.lower,
      ``GL3LLC.RankThree.Correspondence.lower]),
    (3914, #[``GL3LLC.LocalWeil.wild_rank_one,
      ``GL3LLC.LocalWeil.wild_lowering,
      ``GL3LLC.LocalWeil.weil_conductor_lowering,
      ``GL3LLC.RankThree.WeilClass.lower]),
    (4000, #[``GL3LLC.Full.GeneralBlocks.centered_blocks,
      ``GL3LLC.Full.GeneralBlocks.Realizes.dim,
      ``GL3LLC.Full.chains_equiv_of_rank_eq,
      ``GL3LLC.Full.block_theorem,
      ``GL3LLC.Full.blocks_spec]),
    (4036, #[``GL3LLC.Full.rank_one_reciprocity,
      ``GL3LLC.Full.segmentMap,
      ``GL3LLC.Full.segmentMap_eps,
      ``GL3LLC.Full.segmentMap_standardL,
      ``GL3LLC.RankTwo.twisted_factors,
      ``GL3LLC.Full.ll₃_spec,
      ``GL3LLC.Full.ll₃_match,
      ``GL3LLC.Full.ll₃_twist,
      ``GL3LLC.Full.ll₃_scalar,
      ``GL3LLC.RankThree.Correspondence.twisted_factors]),
    (4072, #[``GL3LLC.Full.classification,
      ``GL3LLC.Full.quotient_iff,
      ``GL3LLC.Full.quotient_unique,
      ``GL3LLC.Full.J]),
    (4080, #[``GL3LLC.Full.full_GL3_correspondence,
      ``GL3LLC.Full.prescribed_iff,
      ``GL3LLC.Full.LL_twisted_factors,
      ``GL3LLC.Full.Parameter.standardL,
      ``GL3LLC.Full.Parameter.eps,
      ``GL3LLC.Full.LL_twist,
      ``GL3LLC.Full.LL_scalar,
      ``GL3LLC.Full.LL_supercuspidal_iff]),
    (4130, #[``GL3LLC.Full.LL_nonsupercuspidal,
      ``GL3LLC.Full.determinant_and_steinberg]),
    (4161, #[``GL3LLC.CloseFields.Proximity.moduleIso_unique,
      ``GL3LLC.CloseFields.Proximity.exists_compatibleAdd,
      ``GL3LLC.CloseFields.Proximity.transport_character,
      ``GL3LLC.CloseFields.Proximity.exists_transport,
      ``GL3LLC.CloseFields.Proximity.Transport.local_factors,
      ``GL3LLC.CloseFields.WeilTransport.all_ranks,
      ``GL3LLC.CloseFields.WeilTransport.Paired.unique,
      ``GL3LLC.CloseFields.WeilTransport.Paired.invariants]),
    (4172, #[``GL3LLC.CloseFields.Proximity.regularClassEquiv,
      ``GL3LLC.CloseFields.Proximity.finite_type_transport,
      ``GL3LLC.CloseFields.Proximity.induction_epsilon,
      ``GL3LLC.CloseFields.Proximity.TypeTransfer.factors,
      ``GL3LLC.CloseFields.Proximity.paired_induction_bijection]),
    (4230, #[``GL3LLC.CloseFields.sharp_bounds,
      ``GL3LLC.CloseFields.Proximity.TypeTransfer.comparison,
      ``GL3LLC.CloseFields.Proximity.inverse_match,
      ``GL3LLC.CloseFields.small_conductor_comparison])]
  let mut prev : Nat := 0
  let mut seen : NameSet := {}
  let mut total : Nat := 0
  unless rows.size == 97 do throwError "Manuscript row count changed"
  for (line, names) in rows do
    if line ≤ prev || names.isEmpty then throwError "Invalid row for L{line}"
    prev := line
    for name in names do
      if seen.contains name then continue
      seen := seen.insert name
      total := total + 1
      for ax in ← Lean.collectAxioms name do
        if ax == ``sorryAx then throwError "Admission in {name} at L{line}"
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax || permitted.contains ax do
          throwError "Unregistered dependency {ax} in {name} at L{line}"
  let mut additional : Nat := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless [`GL3LLC.ManuscriptLocalAudit, `GL3LLC.ManuscriptFourierAudit,
        `GL3LLC.ManuscriptMixedAudit, `GL3LLC.ManuscriptGlobalAudit,
        `GL3LLC.ManuscriptCenteredBlocks, `GL3LLC.ManuscriptWeilTransport].contains mod do continue
    for c in data.constants do
      unless c.isTheorem && !seen.contains c.name do continue
      additional := additional + 1
      for ax in ← Lean.collectAxioms c.name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax || permitted.contains ax do
          throwError "Unexpected dependency {ax} in {c.name}"
  logInfo m!"Also checked {additional} auxiliary proof declarations from the audit modules"
  logInfo m!"Checked {rows.size} manuscript rows, {total} declarations and {sources.size} external inputs"

end GL3LLC.ManuscriptAudit
