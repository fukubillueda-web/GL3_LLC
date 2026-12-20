import GL3LLC.StationaryNormDualAllDepths
import GL3LLC.StationaryTwistedQuadratic
import GL3LLC.StationaryOneTermEvaluation

/-!
# Actual cubic stationary summation: the one-term parity

This proves the odd-Swan-conductor branch of `lem:cubic-stationary-sum`
for the actual norm-twisted character and the computational local constant.
The norm-dual correction, exact conductor, stationary unit and finite sum
are all constructed. No stationary-sum or scalar-value certificate is an input.
The other parity has a residual Gaussian and is treated separately.
-/

open LanglandsFirstMainLemma
open GL3LLC.CubicStationaryArithmetic

namespace GL3LLC.StationaryCubicOneTerm

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] [IsTopologicalRing F] [IsModuleTopology F E]

/-- Cubic stationary summation when `nstar = S-w` is odd. The computed
local constant is evaluated for every admissible denominator. The nonzero
base coefficient covers the wild-twist case; tame twists with coefficient
zero are handled separately. -/
theorem exists_cubic_stationary_sum_one_term
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w d : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (hodd : Odd (nstar m w d))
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
            (psiE.character (-(q ^ 2 / (2 * (x : E)))) : ℂ) := by
  obtain ⟨q, hq, hdual, hzero⟩ :=
    StationaryNormDualAllDepths.exists_stationary_norm_dual F E hdeg hres
      m w d hm hw hmw hprime psiF hcondF psiE hcondE c hc pi hpi hderiv
  obtain ⟨hquad, halphaOrd, hconductor⟩ :=
    StationaryTwistedQuadratic.twisted_quadratic_order_and_conductor
      F E hdeg hram hres hchar m w d hm hw hmw hprime pi hpi hderiv
      psiF hcondF psiE hcondE htrace chi nu beta c q hbeta hc hchi hnu hq hdual
  let theta : LocalQuasiCharData E := ⟨chi * nu.compNorm, nstar m w d + 1, hconductor⟩
  have hxOrd := StationaryActualDenominatorCompletion.actualStationaryXnu_order
    F E m d hprime hram beta c hbeta hc
  change ord E (beta + algebraMap F E c) = _ at hxOrd
  have hx0 : beta + algebraMap F E c ≠ 0 :=
    (ord_ne_top_iff E).1 (by rw [hxOrd]; simp)
  have ha0 : beta + algebraMap F E c + q ≠ 0 :=
    (ord_ne_top_iff E).1 (by rw [halphaOrd]; simp)
  let x : Eˣ := Units.mk0 (beta + algebraMap F E c) hx0
  let alpha : Eˣ := Units.mk0 (beta + algebraMap F E c + q) ha0
  refine ⟨q, theta, x, hq, hdual, hzero, rfl, rfl, rfl, ?_⟩
  intro Gamma
  obtain ⟨r, hr⟩ := hodd
  have hb := stationary_basic (d := d) hm hw hmw hprime
  have hwm : w ≤ S m d := by unfold S; omega
  have hshift : statDepth m w d + w + d ≤ S m d := by
    have hd := hb.1
    have hjk : statDepth m w d ≤ kstar m w d := Nat.min_le_left _ _
    unfold nstar at hd
    unfold kstar at hjk
    omega
  have hjr : statDepth m w d ≤ r + 1 := by
    have hjhalf : statDepth m w d ≤ (nstar m w d + 1) / 2 := Nat.min_le_right _ _
    omega
  have ha : ord E (alpha : E) =
      ((-((theta.conductor : ℤ) + psiE.conductor)) : WithTop ℤ) := by
    change ord E (beta + algebraMap F E c + q) = _
    rw [halphaOrd, hcondE]
    congr 1
    change -(S m d : ℤ) = -(((nstar m w d + 1 : ℕ) : ℤ) + ((w : ℤ) - 1))
    unfold nstar
    omega
  have h2F : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2E : ord E (2 : E) = 0 := by
    simpa only [map_ofNat, h2F, nsmul_zero] using ord_algebraMap F E (2 : F)
  have hformula := StationaryOneTermEvaluation.deltaFinite_eq_scalar_shift_even
    E theta psiE w d (S m d) (statDepth m w d) (r + 1)
    (by change nstar m w d + 1 = 2 * (r + 1); omega)
    (by change 1 < nstar m w d + 1; omega)
    hcondE x alpha q rfl ha hxOrd (by simpa only [neg_add, sub_eq_add_neg] using hq)
    h2E hb.2.1 hjr hshift hb.2.2.2 hquad Gamma
  rw [hformula]
  change ((chi x : ℂ) * (nu (normUnits F E x) : ℂ))⁻¹ * _ * _ = _
  rw [mul_inv]

end GL3LLC.StationaryCubicOneTerm

