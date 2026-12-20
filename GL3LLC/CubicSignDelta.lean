import GL3LLC.ClassicalFiniteReciprocity
import GL3LLC.CubicDiscriminantCharacter

/-!
# The embedding sign and the discriminant local constant

The sign of the action on embeddings pulls back by finite reciprocity to
the quadratic character of the basis discriminant. Uniqueness of conductor
data lets the rank-one law apply to every admissible denominator for the
given character data, including those from the cubic parity computation.
-/

namespace GL3LLC.CubicSignDelta

open LanglandsFirstMainLemma ClassicalArtinLocalConstants ClassicalFiniteReciprocity
open ClassicalQuadraticNormCharacter FiniteGaloisRepresentations
open CubicDiscriminantCharacter CubicDiscriminantSquareClass
open scoped Classical

variable (F E L : Type) [Field F] [Field E] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  [Module.Finite F E] [Algebra.IsSeparable F E]
  [Module.Finite F L] [IsGalois F L]

/-- For any finite separable extension, the Artin root number of the
embedding sign is the finite local constant of the discriminant character
computed in any basis. Separability ensures its discriminant is nonzero. -/
theorem rootNumber_sign_eq_deltaFinite_of_basis
    (hchar : ringChar (ResidueField F) ≠ 2)
    {i : Type} [Fintype i] [dec : DecidableEq i] (b : Module.Basis i F E)
    (delta : LocalQuasiCharData F)
    (hdelta : delta.character = quadraticNormCharacter F hchar
      (Units.mk0 (Algebra.discr F b) (Algebra.discr_not_zero_of_basis F b)))
    (psi : LocalAddCharData F) (Gamma : AdmissibleGamma F delta psi) :
    (rootNumber F L psi (lineRep (permutationSign (L ≃ₐ[F] L) (E →ₐ[F] L))) : ℂ) =
      deltaFinite delta psi Gamma := by
  have hdec : dec = Classical.typeDecidableEq i := Subsingleton.elim _ _
  subst dec
  have hdata : delta = canonicalLocalQuasiCharData F
      (reciprocityCharacter F L (permutationSign (L ≃ₐ[F] L) (E →ₐ[F] L))) := by
    apply LocalQuasiCharData.eq_of_character_eq
    exact hdelta.trans (reciprocity_sign_eq_quadraticNormCharacter F E L hchar i b).symm
  subst delta
  exact rootNumber_line F L psi _ Gamma

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E]

/-- Specialization to the discriminant character of the uniformizer
power basis used in the cubic local constant calculation. -/
theorem rootNumber_sign_eq_deltaFinite
    (hchar : residueCharacteristic F = 3)
    (hres : residueDegree F E = 1) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (delta : LocalQuasiCharData F)
    (hdelta : delta.character = discriminantCharacter F E hchar hres pi hpi)
    (psi : LocalAddCharData F) (Gamma : AdmissibleGamma F delta psi) :
    (rootNumber F L psi (lineRep (permutationSign (L ≃ₐ[F] L) (E →ₐ[F] L))) : ℂ) =
      deltaFinite delta psi Gamma :=
  rootNumber_sign_eq_deltaFinite_of_basis F E L (residue_char_ne_two F hchar)
    (uniformizerPowerBasis F E hres pi hpi).basis delta hdelta psi Gamma

end GL3LLC.CubicSignDelta
