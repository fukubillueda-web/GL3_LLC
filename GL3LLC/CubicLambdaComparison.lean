import GL3LLC.CubicInductionRatio
import GL3LLC.CubicSignDelta

/-!
# Cubic induction and the discriminant local constant

The Langlands quotient is identified with the same rank-one finite sum
for every finite Galois overfield. This also proves independence of the
overfield by using one basis and one denominator for both evaluations.
-/

namespace GL3LLC.CubicInductionConstant

open LanglandsFirstMainLemma ClassicalQuadraticNormCharacter CubicDiscriminantCharacter

open scoped Classical

noncomputable section

variable (F E L : Type) [Field F] [Field E] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  [Module.Finite F L] [IsGalois F L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension F L]

/-- The cubic induction constant at any basis discriminant in odd residue
characteristic, for every admissible finite-sum denominator. -/
theorem lambdaOver_eq_deltaFinite_of_basis
    (hdeg : Module.finrank F E = 3) (hchar : ringChar (ResidueField F) ≠ 2)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (delta : LocalQuasiCharData F)
    (hdelta : delta.character = quadraticNormCharacter F hchar
      (Units.mk0 (Algebra.discr F b) (Algebra.discr_not_zero_of_basis F b)))
    (psi : LocalAddCharData F) (Gamma : AdmissibleGamma F delta psi) :
    (lambdaOver F E L psi : ℂ) = deltaFinite delta psi Gamma := by
  rw [lambdaOver_eq_sign F E L psi hchar hdeg]
  exact CubicSignDelta.rootNumber_sign_eq_deltaFinite_of_basis
    F E L hchar b delta hdelta psi Gamma

/-- No choice of normal closure or of a larger finite Galois overfield
affects the cubic quotient. -/
theorem lambdaOver_independent
    (M : Type) [Field M] [Algebra E M] [Algebra F M] [IsScalarTower F E M]
    [Module.Finite F M] [IsGalois F M]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [ValuativeExtension F M]
    (hdeg : Module.finrank F E = 3) (hchar : ringChar (ResidueField F) ≠ 2)
    (psi : LocalAddCharData F) :
    lambdaOver F E L psi = lambdaOver F E M psi := by
  classical
  let b := Module.finBasis F E
  let delta := canonicalLocalQuasiCharData F (quadraticNormCharacter F hchar
    (Units.mk0 (Algebra.discr F b) (Algebra.discr_not_zero_of_basis F b)))
  obtain ⟨Gamma⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := delta) (ψ := psi)
  apply Units.ext
  exact (lambdaOver_eq_deltaFinite_of_basis F E L hdeg hchar b delta rfl psi Gamma).trans
    (lambdaOver_eq_deltaFinite_of_basis F E M hdeg hchar b delta rfl psi Gamma).symm

/-- The totally ramified specialization in residue characteristic three,
with the actual uniformizer power basis of the extension. -/
theorem lambdaOver_eq_deltaFinite
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (delta : LocalQuasiCharData F)
    (hdelta : delta.character = discriminantCharacter F E hchar hres pi hpi)
    (psi : LocalAddCharData F) (Gamma : AdmissibleGamma F delta psi) :
    (lambdaOver F E L psi : ℂ) = deltaFinite delta psi Gamma := by
  rw [lambdaOver_eq_sign F E L psi (residue_char_ne_two F hchar) hdeg]
  exact CubicSignDelta.rootNumber_sign_eq_deltaFinite
    F E L hchar hres pi hpi delta hdelta psi Gamma

end

end GL3LLC.CubicInductionConstant
