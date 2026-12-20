import GL3LLC.CubicLambdaComparison
import GL3LLC.CubicDiscriminantGaussianInt
import GL3LLC.CubicDiscriminantGaussian

/-!
# Cubic induction and the quadratic constants

The two rows of the lambda table and the four parities in
`eq:sep-low-gauss-match` follow for the quotient of actual Artin root
numbers. The integer version constructs the leading unit. The stationary
version accepts a particular representative and proves it agrees with
the computed one.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicLambdaGaussian

open CubicInductionConstant CubicDiscriminantCharacter StationaryLeadingTrace

variable (F E L : Type) [Field F] [Field E] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
  [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  [Module.Finite F L] [IsGalois F L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension F L]

variable (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (hchar : residueCharacteristic F = 3)
  (w : ℕ) (pi : ringOfIntegers E)
  (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (hderiv : ord E (Polynomial.aeval (pi : E)
    (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
  (r : ResidueField F ≃+* ResidueField E)
  (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
  (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
  (Psi : FiniteAddChar (ResidueField F)) (hPsi : Psi ≠ 1)
  (hnorm : ∀ z : ResidueField F, (psi.character (teichmuller F z : F) : ℂ) = Psi z)

include hdeg hres hchar hr hpsi hPsi hnorm in
/-- The two values of the cubic induction constant according to the parity
of the wild different. -/
theorem lambdaOver_table :
    letI := residueFieldFintype F
    (lambdaOver F E L psi : ℂ) =
      if Even w then finiteQuadraticChar (ResidueField F)
        (-(r.symm (leadingDerivativeResidue F E w pi hpi hderiv)))
      else CubicQuadraticGauss.G (ResidueField F) Psi 1 := by
  letI := residueFieldFintype F
  obtain ⟨delta, hdelta, _, hvalue⟩ :=
    CubicDiscriminantLocalConstant.exists_discriminant_local_constant
      F E hdeg hres hchar w pi hpi hderiv r hr psi hpsi Psi hPsi hnorm
  obtain ⟨Gamma⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := delta) (ψ := psi)
  exact (lambdaOver_eq_deltaFinite F E L hdeg hres hchar pi hpi delta hdelta psi Gamma).trans
    (hvalue Gamma)

variable (PsiE : FiniteAddChar (ResidueField E))
  (hcompat : ∀ z : ResidueField F, PsiE (r z) = Psi z)

include hdeg hr hpsi hPsi hnorm hcompat in
/-- The manuscript's induction and Gaussian comparison for an arbitrary
integer S. In particular it covers positive valuations of y. -/
theorem exists_lambdaOver_gaussian (S : ℤ) (y : Eˣ)
    (hy : ord E (y : E) = (-S : WithTop ℤ)) :
    letI := residueFieldFintype F
    ∃ a : ringOfIntegers E, (a : E) = (y : E) * (pi : E) ^ S ∧
      ord E (a : E) = 0 ∧ IsUnit a ∧ residueMap E a ≠ 0 ∧
      (lambdaOver F E L psi : ℂ) *
        (discriminantCharacter F E hchar hres pi hpi (normUnits F E y) : ℂ)⁻¹ *
        CubicGaussianInteger.manuscriptGaussianInt E PsiE
          (leadingDerivativeResidue F E w pi hpi hderiv) (residueMap E a) (S - (w : ℤ)) =
        if Even S then CubicQuadraticGauss.G (ResidueField F) Psi
          (r.symm (residueMap E a)) else 1 := by
  letI := residueFieldFintype F
  obtain ⟨delta, a, hdelta, _, ha, haord, haunit, hares, hvalue⟩ :=
    CubicDiscriminantGaussianInt.exists_discriminant_gaussian_comparison
      F E hdeg hres hchar w pi hpi hderiv r hr psi hpsi Psi hPsi PsiE hcompat hnorm S y hy
  obtain ⟨Gamma⟩ := AdmissibleGamma.exists_admissible (F := F) (χ := delta) (ψ := psi)
  refine ⟨a, ha, haord, haunit, hares, ?_⟩
  rw [lambdaOver_eq_deltaFinite F E L hdeg hres hchar pi hpi delta hdelta psi Gamma,
    ← hdelta]
  exact hvalue Gamma

include hdeg hr hpsi hPsi hnorm hcompat in
/-- The same comparison with the leading representative supplied by
stationary summation, keeping its natural depth index. -/
theorem lambdaOver_gaussian (S : ℕ) (hSw : w ≤ S) (y : Eˣ)
    (hy : ord E (y : E) = (-(S : ℤ) : WithTop ℤ))
    (a : ringOfIntegers E) (ha : (a : E) = (y : E) * (pi : E) ^ S) :
    letI := residueFieldFintype F
    (lambdaOver F E L psi : ℂ) *
      (discriminantCharacter F E hchar hres pi hpi (normUnits F E y) : ℂ)⁻¹ *
      StationaryManuscriptGaussian.manuscriptGaussian E PsiE
        (leadingDerivativeResidue F E w pi hpi hderiv) (residueMap E a) (S - w) =
      if Even S then CubicQuadraticGauss.G (ResidueField F) Psi
        (r.symm (residueMap E a)) else 1 := by
  letI := residueFieldFintype F
  obtain ⟨b, hb, _, _, _, hvalue⟩ := exists_lambdaOver_gaussian
    F E L hdeg hres hchar w pi hpi hderiv r hr psi hpsi Psi hPsi hnorm PsiE hcompat S y hy
  rw [zpow_natCast] at hb
  have hab : a = b := Subtype.ext (ha.trans hb.symm)
  rw [← hab, ← Nat.cast_sub hSw, CubicGaussianInteger.manuscriptGaussianInt_natCast] at hvalue
  simpa only [Int.even_coe_nat] using hvalue

end GL3LLC.CubicLambdaGaussian
