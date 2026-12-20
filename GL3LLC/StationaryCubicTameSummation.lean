import GL3LLC.StationaryTameTwist
import GL3LLC.StationaryGaussianFactor
import GL3LLC.StationaryEvenLocalConstant

/-!
# Actual cubic stationary summation for a tame twist

The norm twist preserves the quadratic coefficient and exact conductor.
Both conductor parities are evaluated by the proved Lamprecht formulas,
using the common stationary Gaussian, an actual residue-field sum.
-/

open LanglandsFirstMainLemma
open GL3LLC.CubicStationaryArithmetic GL3LLC.StationaryGaussianFactor
open scoped BigOperators

namespace GL3LLC.StationaryCubicTameSummation

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] [IsTopologicalRing F] [IsModuleTopology F E]

/-- The actual tame norm twist has the stationary finite local constant
for either parity of `m-w`, for every admissible denominator. -/
theorem exists_tame_cubic_stationary_sum
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (chi : ContinuousQuasiChar E) (nu : ContinuousQuasiChar F) (beta : E)
    (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (hchi : ∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w 0) →
      chi u = psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F 1 → nu u = 1) :
    ∃ (theta : LocalQuasiCharData E) (x : Eˣ),
      theta.character = chi * nu.compNorm ∧
      theta.conductor = m - w + 1 ∧
      (x : E) = beta ∧
      ∀ Gamma : AdmissibleGamma E theta psiE,
        deltaFinite theta psiE Gamma =
          (chi x : ℂ)⁻¹ * (nu (normUnits F E x) : ℂ)⁻¹ *
            (psiE.character (x : E) : ℂ) *
            stationaryGaussian E psiE pi (m - w) (x : E) := by
  obtain ⟨hquad, hconductor⟩ :=
    StationaryTameTwist.tame_twisted_quadratic_and_conductor F E
      hdeg hram hres hchar m w hm hw hmw hprime pi hpi hderiv
      psiE hcondE chi nu beta hbeta hchi hnu
  let theta : LocalQuasiCharData E := ⟨chi * nu.compNorm, m - w + 1, hconductor⟩
  have hbeta0 : beta ≠ 0 := (ord_ne_top_iff E).1 (by rw [hbeta]; simp)
  let x : Eˣ := Units.mk0 beta hbeta0
  refine ⟨theta, x, rfl, rfl, rfl, ?_⟩
  intro Gamma
  have hxOrd : ord E (x : E) =
      ((-((theta.conductor : ℤ) + psiE.conductor)) : WithTop ℤ) := by
    change ord E beta = ((-(((m - w + 1 : ℕ) : ℤ) + psiE.conductor)) : WithTop ℤ)
    rw [hbeta]
    norm_cast
    rw [hcondE]
    omega
  have hlarge : 1 < theta.conductor := by change 1 < m - w + 1; omega
  have h2F : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2E : ord E (2 : E) = 0 := by
    simpa only [map_ofNat, h2F, nsmul_zero] using ord_algebraMap F E (2 : F)
  have hjhalf : statDepth m w 0 ≤ (m - w + 1) / 2 := by
    simpa only [nstar, S, Nat.mul_zero, Nat.max_zero] using
      (show statDepth m w 0 ≤ (nstar m w 0 + 1) / 2 from Nat.min_le_right _ _)
  suffices hformula : deltaFinite theta psiE Gamma =
      (theta.character x : ℂ)⁻¹ * (psiE.character (x : E) : ℂ) *
        stationaryGaussian E psiE pi (m - w) (x : E) by
    rw [hformula]
    change ((chi x : ℂ) * (nu (normUnits F E x) : ℂ))⁻¹ * _ * _ = _
    rw [mul_inv]
  rcases Nat.even_or_odd (m - w) with heven | hodd
  · rw [stationaryGaussian_of_even E psiE pi heven]
    obtain ⟨r, hr⟩ := heven
    have hjr : statDepth m w 0 ≤ r := by omega
    have hquadR : ∀ u : Eˣ, u ∈ unitFiltration E r →
        theta.character u = psiE.character
          ((x : E) * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)) := by
      intro u hu
      exact hquad u (unitFiltration_antitone E hjr hu)
    have hpiOrd : ord E (pi : E) = 1 :=
      (ord_eq_one_iff_isUniformizer E (pi : E)).2 hpi
    have hpi0 : (pi : E) ≠ 0 := (ord_ne_top_iff E).1 (by rw [hpiOrd]; simp)
    let delta : Eˣ := (Units.mk0 (pi : E) hpi0) ^ r
    have hdelta : ord E (delta : E) = ((r : ℤ) : WithTop ℤ) := by
      change ord E ((pi : E) ^ r) = _
      rw [ord_pow, hpiOrd]
      norm_cast
      simp
    have hdeltaSq : (delta : E) ^ 2 = (pi : E) ^ (m - w) := by
      change ((pi : E) ^ r) ^ 2 = _
      rw [← pow_mul, hr]
      congr 1
      omega
    have hformula := StationaryOddLocalConstant.deltaFinite_eq_quadratic_odd
      E theta psiE r (by change m - w + 1 = 2 * r + 1; omega)
      hlarge x hxOrd h2E hquadR Gamma delta hdelta
    simpa only [hdeltaSq] using hformula
  · rw [stationaryGaussian_of_odd E psiE pi hodd, mul_one]
    obtain ⟨r, hr⟩ := hodd
    have hjr : statDepth m w 0 ≤ r + 1 := by omega
    have hlinear := StationaryQuadraticConductor.quadratic_linearization_restrict
      E theta.character psiE.character psiE.conductor psiE.isConductor
      theta.conductor (statDepth m w 0) (r + 1) hjr (by omega)
      (by change m - w + 1 ≤ 2 * (r + 1); omega) (x : E) hxOrd h2E hquad
    exact StationaryEvenLocalConstant.deltaFinite_eq_linearizer_even
      E theta psiE (r + 1) (by change m - w + 1 = 2 * (r + 1); omega)
      hlarge x hxOrd hlinear Gamma

end GL3LLC.StationaryCubicTameSummation
