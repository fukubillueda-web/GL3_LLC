import GL3LLC.CubicDiscriminantLocalConstant
import GL3LLC.CubicDiscriminantNormValue
import GL3LLC.CubicGaussianTransport
import GL3LLC.CubicQuadraticParity

/-!
# The actual discriminant-character Gaussian comparison

This proves the rank-one comparison with `Delta(delta)` for the actual
cubic discriminant character, actual norm, actual leading derivative
residue, and the manuscript Gaussian. It applies in the stationary range
`S >= w`. The equality of this rank-one constant with the cubic induction
constant remains a separate representation-theoretic theorem.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicDiscriminantGaussian

open CubicDiscriminantCharacter StationaryLeadingTrace

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E]

/-- The actual discriminant local constant, norm character, and residual
Gaussian cancel to the parity factor in the manuscript. No caller-supplied
quadratic-character values, conductor, square class, or Gauss identities
are assumed. -/
theorem exists_discriminant_gaussian_comparison
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (Psi : FiniteAddChar (ResidueField F)) (hPsi : Psi ≠ 1)
    (PsiE : FiniteAddChar (ResidueField E))
    (hcompat : ∀ z : ResidueField F, PsiE (r z) = Psi z)
    (hnorm : ∀ z : ResidueField F,
      (psi.character (teichmuller F z : F) : ℂ) = Psi z)
    (S : ℕ) (hSw : w ≤ S)
    (y : Eˣ) (hy : ord E (y : E) = (-(S : ℤ) : WithTop ℤ)) :
    letI := residueFieldFintype F
    ∃ delta : LocalQuasiCharData F, ∃ a : ringOfIntegers E,
      delta.character = discriminantCharacter F E hchar hres pi hpi ∧
      delta.conductor = (if Even w then 0 else 1) ∧
      (a : E) = (y : E) * (pi : E) ^ S ∧
      ord E (a : E) = 0 ∧ IsUnit a ∧ residueMap E a ≠ 0 ∧
      ∀ Gamma : AdmissibleGamma F delta psi,
        deltaFinite delta psi Gamma * (delta.character (normUnits F E y) : ℂ)⁻¹ *
          StationaryManuscriptGaussian.manuscriptGaussian E PsiE
            (leadingDerivativeResidue F E w pi hpi hderiv) (residueMap E a) (S - w) =
          if Even S then CubicQuadraticGauss.G (ResidueField F) Psi
            (r.symm (residueMap E a)) else 1 := by
  letI := residueFieldFintype F
  letI : CharP (ResidueField F) 3 := by
    have hc : ringChar (ResidueField F) = 3 := hchar
    exact hc ▸ inferInstanceAs (CharP (ResidueField F) (ringChar (ResidueField F)))
  obtain ⟨delta, hdelta, hcond, hconstant⟩ :=
    CubicDiscriminantLocalConstant.exists_discriminant_local_constant
      F E hdeg hres hchar w pi hpi hderiv r hr psi hpsi Psi hPsi hnorm
  obtain ⟨a, ha, haord, haunit, hares, hnormValue⟩ :=
    CubicDiscriminantNormValue.exists_discriminantCharacter_norm_value
      F E hdeg hres hchar w pi hpi hderiv r hr S y hy
  refine ⟨delta, a, hdelta, hcond, ha, haord, haunit, hares, ?_⟩
  intro Gamma
  rw [hconstant, hdelta, hnormValue,
    CubicGaussianTransport.manuscriptGaussian_transport F E r Psi PsiE hcompat]
  exact CubicQuadraticParity.quadratic_constants_parity (ResidueField F) Psi hPsi
    (r.symm (leadingDerivativeResidue F E w pi hpi hderiv))
    (r.symm (residueMap E a))
    ((map_ne_zero r.symm).2 (leadingDerivativeResidue_ne_zero F E w pi hpi hderiv))
    ((map_ne_zero r.symm).2 hares) w S hSw

end GL3LLC.CubicDiscriminantGaussian
