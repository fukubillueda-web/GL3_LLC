import GL3LLC.StationaryCubicComplete
import GL3LLC.StationaryManuscriptGaussian

/-!
# The manuscript's cubic stationary summation formula

This combines the actual finite local constant with the normalized finite
Gaussian of the manuscript. The norm-dual correction, twisted conductor,
stationary unit and its leading residue are constructed. The Gaussian's
coefficient is the actual residue of the normalized uniformizer derivative.
Both stationary parities and the tame coefficient-zero case are included.
-/

open LanglandsFirstMainLemma
open GL3LLC.CubicStationaryArithmetic
open GL3LLC.StationaryLeadingTrace GL3LLC.StationaryManuscriptGaussian

namespace GL3LLC.StationaryCubicManuscript

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] [IsTopologicalRing F] [IsModuleTopology F E]

/-- The formula of `lem:cubic-stationary-sum` with the manuscript's actual
derivative residue and leading coefficient, for every admissible denominator.
No stationary-sum or Gaussian-evaluation certificate is assumed. -/
theorem exists_cubic_stationary_sum_manuscript
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w d : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (htrace : psiE.character = psiF.character.compTrace)
    (PsiF : FiniteAddChar (ResidueField F))
    (PsiE : FiniteAddChar (ResidueField E))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ t : ResidueField F, r t = extensionResidueMap F E t)
    (hnormF : ∀ t : ResidueField F,
      (psiF.character (teichmuller F t : F) : ℂ) = PsiF t)
    (hcompat : ∀ t : ResidueField F, PsiE (r t) = PsiF t)
    (chi : ContinuousQuasiChar E) (nu : ContinuousQuasiChar F)
    (beta : E) (c : F)
    (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (hc : (d = 0 ∧ c = 0) ∨
      (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ)))
    (hchi : ∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w d) →
      chi u = psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
      nu u = psiF.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) :
    ∃ (q : E) (theta : LocalQuasiCharData E) (x : Eˣ) (a : ringOfIntegers E),
      q ∈ lattice E (-((w : ℤ) + d)) ∧
      (∀ y : E, y ∈ lattice E (statDepth m w d : ℤ) →
        psiE.character (q * y) = psiF.character (c * Algebra.norm F y)) ∧
      (d < statDepth m w d → q = 0) ∧
      theta.character = chi * nu.compNorm ∧
      theta.conductor = nstar m w d + 1 ∧
      (x : E) = beta + algebraMap F E c ∧
      (a : E) = (x : E) * (pi : E) ^ S m d ∧
      ord E (a : E) = 0 ∧ residueMap E a ≠ 0 ∧
      leadingDerivativeResidue F E w pi hpi hderiv ≠ 0 ∧
      ∀ Gamma : AdmissibleGamma E theta psiE,
        deltaFinite theta psiE Gamma =
          (chi x : ℂ)⁻¹ * (nu (normUnits F E x) : ℂ)⁻¹ *
            (psiE.character (x : E) : ℂ) *
            manuscriptGaussian E PsiE
              (leadingDerivativeResidue F E w pi hpi hderiv)
              (residueMap E a) (nstar m w d) *
            (psiE.character (-(q ^ 2 / (2 * (x : E)))) : ℂ) := by
  obtain ⟨q, theta, x, hq, hdual, hzero, htheta, hconductor, hx, hformula⟩ :=
    StationaryCubicComplete.exists_cubic_stationary_sum_all_twists F E
      hdeg hram hres hchar m w d hm hw hmw hprime pi hpi hderiv
      psiF hcondF psiE hcondE htrace chi nu beta c hbeta hc hchi hnu
  have hxOrder : ord E (x : E) = ((-(S m d : ℤ)) : WithTop ℤ) := by
    rw [hx]
    rcases hc with ⟨rfl, rfl⟩ | ⟨_, hc⟩
    · simpa [S] using hbeta
    · exact StationaryActualDenominatorCompletion.actualStationaryXnu_order
        F E m d hprime hram beta c hbeta hc
  have hSw : w ≤ S m d := by unfold S; omega
  obtain ⟨a, ha, haOrder, haResidue, hD0, hgauss⟩ :=
    exists_stationaryGaussian_eq_manuscript F E hdeg hram hres hchar
      w (S m d) hSw pi hpi hderiv psiF hcondF psiE hcondE htrace
      PsiF PsiE r hr hnormF hcompat (x : E) hxOrder
  refine ⟨q, theta, x, a, hq, hdual, hzero, htheta, hconductor, hx,
    ha, haOrder, haResidue, hD0, ?_⟩
  intro Gamma
  rw [hformula Gamma, nstar, hgauss]

end GL3LLC.StationaryCubicManuscript
