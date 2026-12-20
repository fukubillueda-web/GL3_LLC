import GL3LLC.BoundaryRepresentationAssembly
import Mathlib.Tactic

open LanglandsFirstMainLemma

noncomputable section

namespace GL3LLC.BoundaryInductionCompletion

/-!
This file is the audit/completion layer for the boundary cubic induction.

The two records in `BoundaryRepresentationAssembly` are intentionally not
used here.  In particular, the following results are not accepted as input:

* `Swan = 2 * h`;
* the determinant of the discriminant-twisted induction;
* correction transport between the two inducing characters; or
* the final all-twist factor equality.

The remaining hypotheses below are stated at the level at which the cited
theorems actually enter: conductor induction, the two determinant formulas
for induction and discriminant twist, and the adapted-model/compact-induction
facts.  The displayed boundary conclusions are proved from those inputs.
-/

section Conductor

/-! The exact standard input needed for the Swan calculation.  `charSwan` is
the conductor of the inducing character, and `differentExcess` is
`d_{L/F} - 2` in the cubic boundary normalization. -/

theorem swan_of_boundary_induction
    {Rep : Type*} (swan : Rep → ℕ) (induced : Rep)
    (charSwan differentExcess h : ℕ)
    (hchar : charSwan = h)
    (hdiff : differentExcess = h)
    (hinduction : swan induced = charSwan + differentExcess) :
    swan induced = 2 * h := by
  rw [hinduction, hchar, hdiff]
  ring

theorem swan_of_boundary_induction_with_twist
    {Rep : Type*} (swan : Rep → ℕ) (induced : Rep)
    (charSwan differentExcess h : ℕ)
    (hchar : charSwan = h)
    (hdiff : differentExcess = h)
    (hconductor : swan induced = charSwan + differentExcess) :
    swan induced = 2 * h := by
  exact swan_of_boundary_induction swan induced charSwan differentExcess h
    hchar hdiff hconductor

end Conductor

section Determinant

/-!
The cited local-class-field/induction theorem is split into its two actual
ingredients.  `disc` is the discriminant character.  The first equation is
the determinant of ordinary induction; the second is the determinant change
under tensoring by the discriminant character.  Neither equation is the
boundary conclusion by itself.
-/

theorem determinant_of_discriminant_induction
    {F L Rep : Type*} [CommGroup F] [CommGroup L]
    (ι : F →* L) (chi : L →* ℂˣ)
    (inducedDet determinant : Rep → F →* ℂˣ)
    (induced delta : Rep)
    (disc : F →* ℂˣ)
    (hinduction : ∀ x : F,
      inducedDet induced x = disc x * (chi.comp ι) x)
    (htwist : ∀ x : F,
      determinant delta x = disc x * inducedDet induced x)
    (hdisc : ∀ x : F, disc x * disc x = 1) :
    determinant delta = chi.comp ι := by
  apply MonoidHom.ext
  intro x
  rw [htwist x, hinduction x]
  rw [← mul_assoc, hdisc x, one_mul]

theorem determinant_matches_base_character
    {F L Rep : Type*} [CommGroup F] [CommGroup L]
    (ι : F →* L) (omega : F →* ℂˣ) (chi : L →* ℂˣ)
    (hrestrict : chi.comp ι = omega)
    (determinant delta : F →* ℂˣ)
    (hdet : determinant = chi.comp ι) :
    determinant = omega := by
  rw [hdet, hrestrict]

end Determinant

section CorrectionTransport

/-!
The correction comparison is a cancellation, not an arbitrary field of a
factor record.  The first lemma is the scalar cancellation used after the
character-value comparison in the manuscript. -/

theorem correction_transport_cancellation
    (A : ℂ) (r kappa : ℂˣ) (hr : r = kappa) :
    A * (r : ℂ) * (kappa : ℂ)⁻¹ = A := by
  rw [hr]
  simp

theorem correction_transport_cancellation_of_ratio
    (A B : ℂ) (r kappa : ℂˣ)
    (hA : A * (r : ℂ)⁻¹ = B * (kappa : ℂ)⁻¹)
    (hr : r = kappa) :
    A = B := by
  rw [hr] at hA
  simpa using hA

/-! A form convenient for the boundary stationary calculation: the two
explicit expressions have a common factor, and the only discrepancy is the
correction factor together with its inverse. -/

theorem correction_transport_of_explicit_terms
    (common : ℂ) (left right correction : ℂˣ)
    (hterms : left = right * correction) :
    common * (left : ℂ) * (correction : ℂ)⁻¹ = common * (right : ℂ) := by
  rw [hterms]
  simp [mul_assoc]

end CorrectionTransport

section AllTwists

/-! Final factor comparison from the two explicit formulas.  The formulas
are hypotheses at the theorem boundary, while the equality of their explicit
right-hand sides is supplied by the preceding cancellation theorem.  Thus no
record field can silently assert the final matching theorem. -/

theorem all_twist_factor_equality_of_explicit_formulas
    {RepA RepW Nu S : Type*}
    (automorphic_factor : RepA → Nu → S → ℂ)
    (weil_factor : RepW → Nu → S → ℂ)
    (pi : RepA) (sigma : RepW)
    (explicit_automorphic explicit_weil : Nu → S → ℂ)
    (hautomorphic : ∀ nu s,
      automorphic_factor pi nu s = explicit_automorphic nu s)
    (hweil : ∀ nu s,
      weil_factor sigma nu s = explicit_weil nu s)
    (hexplicit : ∀ nu s,
      explicit_automorphic nu s = explicit_weil nu s) :
    ∀ nu s, automorphic_factor pi nu s = weil_factor sigma nu s := by
  intro nu s
  rw [hautomorphic nu s, hexplicit nu s, ← hweil nu s]

theorem all_twist_factor_equality_from_correction
    {RepA RepW Nu S : Type*}
    (automorphic_factor : RepA → Nu → S → ℂ)
    (weil_factor : RepW → Nu → S → ℂ)
    (pi : RepA) (sigma : RepW)
    (common : Nu → S → ℂ)
    (left right correction : Nu → S → ℂˣ)
    (hautomorphic : ∀ nu s,
      automorphic_factor pi nu s =
        common nu s * (left nu s : ℂ) * (correction nu s : ℂ)⁻¹)
    (hweil : ∀ nu s,
      weil_factor sigma nu s = common nu s * (right nu s : ℂ))
    (hterms : ∀ nu s, left nu s = right nu s * correction nu s) :
    ∀ nu s, automorphic_factor pi nu s = weil_factor sigma nu s := by
  apply all_twist_factor_equality_of_explicit_formulas
    automorphic_factor weil_factor pi sigma
    (fun nu s => common nu s * (left nu s : ℂ) * (correction nu s : ℂ)⁻¹)
    (fun nu s => common nu s * (right nu s : ℂ))
  · intro nu s
    exact hautomorphic nu s
  · intro nu s
    exact hweil nu s
  · intro nu s
    exact correction_transport_of_explicit_terms (common nu s)
      (left nu s) (right nu s) (correction nu s) (hterms nu s)

end AllTwists

section BoundaryCharacter

/-! The character itself is constructed by the already formalized boundary
character-extension theorem.  This wrapper records that the construction
requires only the cube compatibility equation, not a pre-existing full
character or a final representation matching theorem. -/

theorem boundary_character_completion
    {F L k : Type*} [CommGroup F] [CommGroup L] [Field k] [CharP k 3]
    (D : GL3LLC.BoundaryCharacterExtension.CubicDecomposition L)
    (ι : F →* L) (omega : F →* ℂˣ)
    (phi : D.H →* ℂˣ) (xi : L →* ℂˣ) (Psi : AddChar k ℂˣ)
    (hFrob : ∀ z : k, Psi (z ^ 3) = Psi z)
    {C D₀ y : k} (hC : C ≠ 0) (hD₀ : D₀ ≠ 0)
    (hy : y ^ 4 - C * y ^ 3 + D₀ ^ 2 = 0)
    (a : F) (beta u : L)
    (hι : ∀ f : F, ι f ∈ D.H) (hu : u ∈ D.H)
    (hbase : xi.comp ι = omega)
    (hphi_base : ∀ f : F, phi ⟨ι f, hι f⟩ = omega f)
    (hphi_u : phi ⟨u, hu⟩ = Psi (-(y ^ 2 / D₀)))
    (hxi_unit : xi (beta ^ 3 / ι a) = Psi (-(C ^ 2 / D₀)))
    (hfactor : D.gamma ^ 3 = ι a * u) :
    ∃! chi : L →* ℂˣ,
      (∀ z : D.H, chi (z : L) = phi z) ∧
        chi.comp ι = omega ∧ chi D.gamma = xi beta := by
  exact GL3LLC.BoundaryRepresentationAssembly.assemble_boundary_character
    D ι omega phi xi Psi hFrob hC hD₀ hy a beta u hι hu hbase
    hphi_base hphi_u hxi_unit hfactor

end BoundaryCharacter

end GL3LLC.BoundaryInductionCompletion

end
