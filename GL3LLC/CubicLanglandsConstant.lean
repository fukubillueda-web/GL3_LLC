import GL3LLC.CubicLambdaGaussian
import GL3LLC.CubicResidueData
import GL3LLC.CubicNormalOverfield

/-!
# Cubic induction with the local normal closure

The induction constant is an actual ratio of root numbers. The normal
closure, all its local structures, the residue identification and the
trace character are constructed from the original extension.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicInductionConstant

open CubicNormalOverfield CubicResidueData CubicDiscriminantCharacter StationaryLeadingTrace
open scoped CubicNormalOverfield

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The manuscript's lambda quotient evaluated on the normal closure. -/
def langlandsConstant (psi : LocalAddCharData F) : ℂˣ :=
  lambdaOver F E (overfield F E) psi

theorem lambdaOver_eq_langlandsConstant
    (L : Type) [Field L] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [Module.Finite F L] [IsGalois F L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension F L]
    (hdeg : Module.finrank F E = 3) (hchar : ringChar (ResidueField F) ≠ 2)
    (psi : LocalAddCharData F) :
    lambdaOver F E L psi = langlandsConstant F E psi :=
  lambdaOver_independent F E L (overfield F E) hdeg hchar psi

/-- The induction constant equals the finite local constant of the
discriminant character for every basis in odd residue characteristic. -/
theorem langlandsConstant_eq_deltaFinite_of_basis
    (hdeg : Module.finrank F E = 3) (hchar : ringChar (ResidueField F) ≠ 2)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (psi : LocalAddCharData F) :
    let delta := canonicalLocalQuasiCharData F
      (ClassicalQuadraticNormCharacter.quadraticNormCharacter F hchar
        (Units.mk0 (Algebra.discr F b) (Algebra.discr_not_zero_of_basis F b)))
    ∀ Gamma : AdmissibleGamma F delta psi,
      (langlandsConstant F E psi : ℂ) = deltaFinite delta psi Gamma := by
  intro delta Gamma
  exact lambdaOver_eq_deltaFinite_of_basis F E (overfield F E) hdeg hchar b delta rfl psi Gamma

/-- Manuscript lemma `lem:sep-induction-constant`, including the wild
non-Galois case and every admissible denominator. -/
theorem langlandsConstant_eq_deltaFinite
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (psi : LocalAddCharData F) :
    let delta := canonicalLocalQuasiCharData F (discriminantCharacter F E hchar hres pi hpi)
    ∀ Gamma : AdmissibleGamma F delta psi,
      (langlandsConstant F E psi : ℂ) = deltaFinite delta psi Gamma := by
  intro delta Gamma
  exact lambdaOver_eq_deltaFinite F E (overfield F E) hdeg hres hchar pi hpi delta rfl psi Gamma

/-- The two rows of the induction-constant table using the common residue
field, with no overfield or residual-character data to choose. -/
theorem langlandsConstant_table
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1) :
    letI := residueFieldFintype F
    (langlandsConstant F E psi : ℂ) =
      if Even w then finiteQuadraticChar (ResidueField F)
        (-((commonResidue F E hdeg hres).symm (leadingDerivativeResidue F E w pi hpi hderiv)))
      else CubicQuadraticGauss.G (ResidueField F) (basePsi F psi hpsi) 1 :=
  CubicLambdaGaussian.lambdaOver_table F E (overfield F E) hdeg hres hchar w pi hpi hderiv
    (commonResidue F E hdeg hres) (commonResidue_apply F E hdeg hres)
    psi hpsi (basePsi F psi hpsi) (basePsi_ne_one F psi hpsi) (basePsi_normalization F psi hpsi)

/-- The full integer formula `eq:sep-low-gauss-match` in the common residue
field. The leading integral unit is constructed, also when S is negative. -/
theorem exists_langlandsConstant_gaussian
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (S : ℤ) (y : Eˣ) (hy : ord E (y : E) = (-S : WithTop ℤ)) :
    letI := residueFieldFintype F
    let r := commonResidue F E hdeg hres
    let G := CubicQuadraticGauss.G (ResidueField F) (basePsi F psi hpsi)
    let D := r.symm (leadingDerivativeResidue F E w pi hpi hderiv)
    ∃ a : ringOfIntegers E, (a : E) = (y : E) * (pi : E) ^ S ∧
      ord E (a : E) = 0 ∧ IsUnit a ∧ residueMap E a ≠ 0 ∧
      (langlandsConstant F E psi : ℂ) *
        (discriminantCharacter F E hchar hres pi hpi (normUnits F E y) : ℂ)⁻¹ *
        (if Even (S - (w : ℤ)) then G (D * r.symm (residueMap E a) / 2) else 1) =
        if Even S then G (r.symm (residueMap E a)) else 1 := by
  letI := residueFieldFintype F
  obtain ⟨a, ha, haord, haunit, hares, hvalue⟩ := CubicLambdaGaussian.exists_lambdaOver_gaussian
    F E (overfield F E) hdeg hres hchar w pi hpi hderiv (commonResidue F E hdeg hres)
    (commonResidue_apply F E hdeg hres) psi hpsi (basePsi F psi hpsi)
    (basePsi_ne_one F psi hpsi) (basePsi_normalization F psi hpsi)
    (extensionPsi F E hdeg hres psi hpsi) (extensionPsi_compat F E hdeg hres psi hpsi) S y hy
  rw [CubicGaussianInteger.manuscriptGaussianInt_transport F E (commonResidue F E hdeg hres)
    (basePsi F psi hpsi) _ (extensionPsi_compat F E hdeg hres psi hpsi)] at hvalue
  exact ⟨a, ha, haord, haunit, hares, hvalue⟩

end

end GL3LLC.CubicInductionConstant
