import GL3LLC.StationaryCubicOneTerm
import GL3LLC.StationaryCubicGaussian
import GL3LLC.StationaryGaussianFactor

/-!
# Actual cubic stationary summation in both parities

The norm-dual coefficient, exact twisted conductor, actual stationary unit,
and finite local constant are constructed from the field and character data.
The Gaussian is the explicit residue-field sum defined in
`StationaryGaussianFactor`; no arbitrary complex factor is supplied.
-/

open LanglandsFirstMainLemma
open GL3LLC.CubicStationaryArithmetic

namespace GL3LLC.StationaryCubicSummation

open GL3LLC.StationaryGaussianFactor

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] [IsTopologicalRing F] [IsModuleTopology F E]

/-- The actual finite local constant in `lem:cubic-stationary-sum`, for
nonzero `c`, in both stationary parities and the full range `m ≥ 2w`.
Tame twists with the prescribed coefficient `c=0` are treated separately. -/
theorem exists_cubic_stationary_sum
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
    (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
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
  rcases Nat.even_or_odd (nstar m w d) with heven | hodd
  · obtain ⟨q, theta, x, hq, hdual, hzero, htheta, hcond, hx, hformula⟩ :=
      StationaryCubicGaussian.exists_cubic_stationary_sum_gaussian F E
        hdeg hram hres hchar m w d hm hw hmw hprime heven pi hpi hderiv
        psiF hcondF psiE hcondE htrace chi nu beta c hbeta hc hchi hnu
    refine ⟨q, theta, x, hq, hdual, hzero, htheta, hcond, hx, ?_⟩
    intro Gamma
    rw [stationaryGaussian_of_even E psiE pi heven]
    exact hformula Gamma
  · obtain ⟨q, theta, x, hq, hdual, hzero, htheta, hcond, hx, hformula⟩ :=
      StationaryCubicOneTerm.exists_cubic_stationary_sum_one_term F E
        hdeg hram hres hchar m w d hm hw hmw hprime hodd pi hpi hderiv
        psiF hcondF psiE hcondE htrace chi nu beta c hbeta hc hchi hnu
    refine ⟨q, theta, x, hq, hdual, hzero, htheta, hcond, hx, ?_⟩
    intro Gamma
    rw [stationaryGaussian_of_odd E psiE pi hodd, mul_one]
    exact hformula Gamma

end GL3LLC.StationaryCubicSummation

