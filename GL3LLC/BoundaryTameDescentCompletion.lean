import GL3LLC.BoundaryTameDescent
import GL3LLC.BoundaryRepresentationAssembly
import GL3LLC.BoundaryTameCoefficientIntegration
import GL3LLC.BoundaryHensel
import GL3LLC.BoundaryQuarticBridge

/-!
# Completion ledger for the boundary tame-descent argument

This file contains only deductions from the algebraic interfaces already
present in the boundary files.  In particular, it does not turn an
unrelated `Prop` field of `TameSplittingInput` or `SelfTwistConverseInput`
into a theorem.  The local-field construction, the local converse theorem,
and the determinant-extension theorem remain explicit inputs at the points
where the current interfaces do not expose their hypotheses.
-/

namespace GL3LLC.BoundaryTameDescentCompletion

open GL3LLC
open GL3LLC.BoundaryConstruction
open GL3LLC.BoundaryRepresentationAssembly
open GL3LLC.BoundaryTameDescent

/-! ## The quartic/simple-root part -/

theorem quartic_root_is_simple
    {k : Type*} [Field k] [CharP k 3]
    {C D y : k} (hD : D ≠ 0)
    (hy : (boundaryQuartic C D).eval y = 0) :
    IsUnit ((boundaryQuartic C D).derivative.eval y) := by
  exact isUnit_iff_ne_zero.mpr
    (boundaryQuartic_root_separable_char_three hD hy)

theorem quartic_root_has_unique_hensel_lift
    {R : Type*} [CommRing R] [HenselianLocalRing R]
    (f : Polynomial R) (hmonic : f.Monic) (a₀ : R)
    (hroot : f.eval a₀ ∈ IsLocalRing.maximalIdeal R)
    (hsimple : IsUnit (f.derivative.eval a₀)) :
    ∃! a : R, f.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal R := by
  exact BoundaryHensel.simple_root_lift_existsUnique_of_henselian_local
    f hmonic a₀ hroot hsimple

/-! The separable additive equation is the exact finite root-plane statement
used by the splitting construction.  The polynomial/root-field part is
proved here; tameness and the asserted degree of the local splitting field
are not inferred from an untyped `Prop` field. -/

theorem boundary_additive_root_plane_has_nine_distinct_roots
    {K : Type*} [Field K] [CharP K 3] {s A : K} (hA : A ≠ 0)
    (P : BoundaryLeadingRootPlane K s A) :
    P.rootSet.card = 9 := by
  exact P.card_rootSet

theorem boundary_additive_polynomial_roots_are_exactly_the_plane
    {K : Type*} [Field K] [CharP K 3] {s A : K} (hA : A ≠ 0)
    (P : BoundaryLeadingRootPlane K s A) :
    (boundaryAdditivePolynomial s A).roots = P.rootSet.val := by
  exact boundaryAdditivePolynomial_roots_eq_rootPlane hA P

theorem nonzero_additive_root_gives_quartic_root
    {K : Type*} [Field K] [CharP K 3]
    {s A c : K} (hc : c ≠ 0)
    (hroot : boundaryAdditiveEquation s A c = 0) :
    (s + c ^ 2) ^ 4 - s * (s + c ^ 2) ^ 3 + A ^ 2 = 0 := by
  exact boundary_quartic_of_nonzero_additive_root hc hroot

/-! ## The norm coefficient contribution -/

theorem norm_pullback_coefficient_bound
    {M N : Type*} (D : NormCoefficientData M N)
    (i : Nat) (x : M) (j : Nat) (hi : i ≤ D.degree)
    (hj : j ≤ D.valM x) :
    (i * j + D.ramificationIndex - 1) / D.ramificationIndex ≤
      D.valN (D.coefficient i x) := by
  exact normCoefficientData_bound D i x j hi hj

theorem norm_pullback_depth_is_the_ceiling
    (D : TameNormPullbackData) (i j : Nat) :
    D.normCoefficientDepth i j = (i * j + D.e - 1) / D.e := by
  exact normCoefficientDepth_lower_bound D i j

theorem norm_pullback_boundary_scaling
    (D : TameNormPullbackData) : 4 * D.b = D.e * D.m := by
  exact tame_boundary_integer D

theorem norm_pullback_swan_recovery
    (D : TameNormPullbackData) {sw : Nat}
    (hscale : D.e * sw = D.mT) : sw = D.m := by
  exact tame_boundary_swan_recovery D hscale

/-! ## The finite self-twist consequences -/

theorem self_twist_plane_cardinality
    {Rep Char : Type*} [CommGroup Char]
    (D : FiniteSelfTwistData Rep Char) : D.twistSet.card = 9 := by
  exact D.card_twistSet

theorem self_twist_membership_is_exactly_the_plane
    {Rep Char : Type*} [CommGroup Char]
    (D : FiniteSelfTwistData Rep Char) (c : Char) :
    c ∈ D.twistSet ↔ D.selfTwist c := by
  exact D.mem_twistSet_iff c

theorem self_twist_set_is_forced_by_a_nine_element_bound
    {Rep Char : Type*} [CommGroup Char]
    (D : FiniteSelfTwistData Rep Char) (X : Finset Char)
    (hsub : D.twistSet ⊆ X) (hcard : X.card ≤ 9) :
    X = D.twistSet := by
  exact D.eq_twistSet_of_card_le X hsub hcard

/-! A comparison indexed by the concrete plane is enough for Galois
invariance.  The conclusion is therefore not an input, although the
comparison itself is the local calculation that must be supplied by the
representation-theoretic construction. -/

theorem galois_invariance_from_indexed_comparison
    {Rep Char H : Type*} [CommGroup Char] [Group H]
    (D : FiniteSelfTwistData Rep Char)
    (conjugate : Rep → H → Rep)
    (hcomparison : ∀ g, ∃ x : TwistPlane,
      D.Iso (conjugate D.tau g) (D.twist D.tau (D.character x))) :
    ∀ g, D.Iso (conjugate D.tau g) D.tau := by
  intro g
  obtain ⟨x, hx⟩ := hcomparison g
  exact D.iso_trans hx
    (D.twist_self_iso (D.character x) (D.realizes_selfTwist x))

theorem galois_invariance_from_frame_comparison
    {Rep Char H : Type*} [CommGroup Char] [Group H]
    (D : FiniteSelfTwistData Rep Char)
    (C : GaloisFrameComparison Rep Char H D) :
    ∀ g, D.Iso (C.conjugate D.tau g) D.tau := by
  exact galois_invariance_from_finite_frame D C

/-! The determinant conclusion available from the current generic interface
is the explicit equality stored by a determinant certificate.  The existence
of that certificate is deliberately not postulated here: it is the separate
determinant-extension/local-descent obligation. -/

theorem determinant_certificate_has_the_prescribed_determinant
    {RepF RepT Det : Type*}
    (D : DeterminantDescentCertificate RepF RepT Det) :
    D.determinant D.sigma = D.prescribed_determinant := by
  exact D.determinant_is_prescribed

/-! The one fully assembled determinant calculation already exposed by the
boundary representation layer. -/

theorem assembled_cubic_determinant_is_base_character
    {F L RepW : Type*} [CommGroup F] [CommGroup L]
    (R : ∀ chi : L →* ℂˣ, CubicInductionFormulas F L RepW 0 chi)
    (ι : F →* L) (omega : F →* ℂˣ)
    (hRι : ∀ chi, (R chi).ι = ι)
    (chi : L →* ℂˣ)
    (hbase : chi.comp ι = omega) :
    (R chi).determinant ((R chi).delta ((R chi).induced chi)) = omega := by
  have hdet := (R chi).determinant_formula
  rw [hdet, hRι chi, hbase]

end GL3LLC.BoundaryTameDescentCompletion
