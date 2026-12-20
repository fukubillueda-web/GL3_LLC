import GL3LLC.StationaryCubicSummation
import GL3LLC.StationaryCubicTameSummation
import GL3LLC.StationaryGaussianNormalization

/-!
# Actual cubic stationary summation in both parities

The norm-dual coefficient, exact twisted conductor, actual stationary unit,
and finite local constant are constructed from the field and character data.
The Gaussian is the explicit residue-field sum defined in
`StationaryGaussianFactor`; no arbitrary complex factor is supplied.
-/

open LanglandsFirstMainLemma
open GL3LLC.CubicStationaryArithmetic

namespace GL3LLC.StationaryCubicComplete

open GL3LLC.StationaryGaussianFactor

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] [IsTopologicalRing F] [IsModuleTopology F E]

/-- The actual finite local constant in `lem:cubic-stationary-sum`, for
all coefficient depths and both stationary parities in the full range
`m ≥ 2w`. The tame branch uses the prescribed coefficient `c=0`. -/
theorem exists_cubic_stationary_sum_all_twists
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
    (chi : ContinuousQuasiChar E) (nu : ContinuousQuasiChar F)
    (beta : E) (c : F)
    (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (hc : (d = 0 ∧ c = 0) ∨
      (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ)))
    (hchi : ∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w d) →
      chi u = psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
      nu u = psiF.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) :
    ∃ (q : E) (theta : LocalQuasiCharData E) (x : Eˣ),
      q ∈ lattice E (-((w : ℤ) + d)) ∧
      (∀ y : E, y ∈ lattice E (statDepth m w d : ℤ) →
        psiE.character (q * y) = psiF.character (c * Algebra.norm F y)) ∧
      (d < statDepth m w d → q = 0) ∧
      theta.character = chi * nu.compNorm ∧
      theta.conductor = nstar m w d + 1 ∧
      (x : E) = beta + algebraMap F E c ∧
      ∀ Gamma : AdmissibleGamma E theta psiE,
        deltaFinite theta psiE Gamma =
          (chi x : ℂ)⁻¹ * (nu (normUnits F E x) : ℂ)⁻¹ *
            (psiE.character (x : E) : ℂ) *
            stationaryGaussian E psiE pi (nstar m w d) (x : E) *
            (psiE.character (-(q ^ 2 / (2 * (x : E)))) : ℂ) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨_, hc⟩
  · have htame : ∀ u : Fˣ, u ∈ unitFiltration F 1 → nu u = 1 := by
      simpa using hnu
    obtain ⟨theta, x, htheta, hcond, hx, hformula⟩ :=
      StationaryCubicTameSummation.exists_tame_cubic_stationary_sum F E
        hdeg hram hres hchar m w hm hw hmw hprime pi hpi hderiv
        psiE hcondE chi nu beta hbeta hchi htame
    refine ⟨0, theta, x, by simp, ?_, by simp, htheta, ?_, ?_, ?_⟩
    · intro y hy
      simp
    · simpa [nstar, S] using hcond
    · simpa using hx
    · intro Gamma
      simpa [nstar, S] using hformula Gamma
  · exact StationaryCubicSummation.exists_cubic_stationary_sum F E
      hdeg hram hres hchar m w d hm hw hmw hprime pi hpi hderiv
      psiF hcondF psiE hcondE htrace chi nu beta c hbeta hc hchi hnu

end GL3LLC.StationaryCubicComplete

