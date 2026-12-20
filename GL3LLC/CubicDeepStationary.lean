import GL3LLC.CubicInductionDeterminant
import GL3LLC.CubicTwistLinearizer
import GL3LLC.StationaryCubicManuscript

/-!
# The discriminant twist in deep cubic stationary summation

We evaluate the product of the induction constant and the local constant
of the norm-twisted inducing character. The coefficient for each twist,
the trace conductor, the leading unit and the Gaussian comparison are all
constructed. This is the local-constant calculation in `thm:sep-deep`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicDeepStationary

open CubicInductionConstant CubicResidueData CubicDiscriminantCharacter
open CubicStationaryArithmetic ArtinTraceCharacter
open scoped CubicNormalOverfield

theorem deep_depths (m w d : ℕ) (hdeep : 3 * w < m) :
    d < statDepth m w d ∧ (m + 1 - w) / 2 ≤ statDepth m w d := by
  unfold statDepth nstar kstar S
  omega

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The discriminant character is tame in both rows of the conductor table. -/
theorem discriminant_trivial_on_principal
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1) :
    QuasiCharTrivialOnUnitFiltration F (discriminantCharacter F E hchar hres pi hpi) 1 := by
  obtain ⟨delta, hdelta, hcond, _⟩ :=
    CubicDiscriminantLocalConstant.exists_discriminant_local_constant
      F E hdeg hres hchar w pi hpi hderiv (commonResidue F E hdeg hres)
      (commonResidue_apply F E hdeg hres) psi hpsi (basePsi F psi hpsi)
      (basePsi_ne_one F psi hpsi) (basePsi_normalization F psi hpsi)
  rw [← hdelta, delta.trivialOnUnitFiltration_iff, hcond]
  split <;> omega

variable [IsTopologicalRing F] [IsModuleTopology F E]

set_option maxHeartbeats 1000000 in
/-- For any twist, the deep quadratic restriction in the manuscript
suffices for the actual stationary formula. The trace of the scalar c
is retained as 3c, including in mixed characteristic. -/
theorem exists_deep_twisted_local_constant
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w : ℕ) (hw : 0 < w) (hdeep : 3 * w < m) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (xi : ContinuousQuasiChar E) (beta : E)
    (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (hxi : ∀ u : Eˣ, u ∈ unitFiltration E ((m + 1 - w) / 2) →
      xi u = (traceAddCharData F E psi).character
        (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))
    (nu : LocalQuasiCharData F) :
    letI := residueFieldFintype F
    let d := nu.conductor - 1
    let delta := discriminantDet F E
    let psiE := traceAddCharData F E psi
    ∃ (c : F) (theta : LocalQuasiCharData E) (x : Eˣ) (a : ringOfIntegers E),
      ((d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) ∧
      (∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
        nu.character u = psi.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) ∧
      theta.character = xi * (nu.character * delta).compNorm ∧
      theta.conductor = S m d - w + 1 ∧
      (x : E) = beta + algebraMap F E c ∧
      (a : E) = (x : E) * (pi : E) ^ S m d ∧
      ord E (a : E) = 0 ∧ residueMap E a ≠ 0 ∧
      ∀ Gamma : AdmissibleGamma E theta psiE,
        (langlandsConstant F E psi : ℂ) * deltaFinite theta psiE Gamma =
          (xi x : ℂ)⁻¹ * (nu.character (normUnits F E x) : ℂ)⁻¹ *
          (psi.character (Algebra.trace F E beta + 3 * c) : ℂ) *
          (if Even (S m d) then CubicQuadraticGauss.G (ResidueField F)
            (basePsi F psi hpsi) ((commonResidue F E hdeg hres).symm (residueMap E a))
           else 1) := by
  letI := residueFieldFintype F
  let d := nu.conductor - 1
  let delta := discriminantCharacter F E hchar hres pi hpi
  let psiE := traceAddCharData F E psi
  have hram := ramification_three F E hdeg hres
  have hcE := CubicTraceImage.traceAddCharData_conductor F E hdeg hres w pi hpi hderiv psi hpsi
  obtain ⟨c, hc, hnu⟩ := CubicTwistLinearizer.exists_coefficient F hchar psi hpsi nu d rfl
  have ht := discriminant_trivial_on_principal F E hdeg hres hchar w pi hpi hderiv psi hpsi
  have htwist (u : Fˣ) (hu : u ∈ unitFiltration F (d / 3 + 1)) :
      (nu.character * delta) u = psi.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)) := by
    have hd : delta u = 1 := ht u (unitFiltration_antitone F (by omega) hu)
    rw [ContinuousQuasiChar.mul_apply, hd, mul_one, hnu u hu]
  obtain ⟨hj, hj'⟩ := deep_depths m w d hdeep
  obtain ⟨q, theta, x, a, _, _, hzero, htheta, hcond, hx, ha, haord, hares, _, hvalue⟩ :=
    StationaryCubicManuscript.exists_cubic_stationary_sum_manuscript F E
      hdeg hram hres hchar m w d (by omega) hw (by omega) hprime pi hpi hderiv
      psi hpsi psiE hcE rfl (basePsi F psi hpsi) (extensionPsi F E hdeg hres psi hpsi)
      (commonResidue F E hdeg hres) (commonResidue_apply F E hdeg hres)
      (basePsi_normalization F psi hpsi) (extensionPsi_compat F E hdeg hres psi hpsi)
      xi (nu.character * delta) beta c hbeta hc
      (fun u hu => hxi u (unitFiltration_antitone E hj' hu)) htwist
  have hdet : discriminantDet F E = delta :=
    discriminantDet_eq_discriminantCharacter F E hchar hres pi hpi
  refine ⟨c, theta, x, a, hc, hnu, ?_, hcond, hx, ha, haord, hares, ?_⟩
  · rw [hdet]
    exact htheta
  intro Gamma
  have hxord : ord E (x : E) = ((-(S m d : ℤ)) : WithTop ℤ) := by
    rw [hx]
    rcases hc with ⟨hd, hzero'⟩ | ⟨_, hc'⟩
    · simpa [hd, hzero', S] using hbeta
    · exact StationaryActualDenominatorCompletion.actualStationaryXnu_order
        F E m d hprime hram beta c hbeta hc'
  have hg := CubicLambdaGaussian.lambdaOver_gaussian F E (CubicNormalOverfield.overfield F E)
    hdeg hres hchar w pi hpi hderiv (commonResidue F E hdeg hres)
    (commonResidue_apply F E hdeg hres) psi hpsi (basePsi F psi hpsi)
    (basePsi_ne_one F psi hpsi) (basePsi_normalization F psi hpsi)
    (extensionPsi F E hdeg hres psi hpsi) (extensionPsi_compat F E hdeg hres psi hpsi)
    (S m d) (by unfold S; omega) x hxord a ha
  have htX : psiE.character (x : E) = psi.character (Algebra.trace F E beta + 3 * c) := by
    rw [hx, traceAddCharData_apply, map_add, Algebra.trace_algebraMap, hdeg, nsmul_eq_mul]
    norm_num
  rw [hvalue Gamma, hzero hj, htX, ← hg, ContinuousQuasiChar.mul_apply, Units.val_mul,
    mul_inv_rev]
  have hz : psiE.character 0 = 1 := by simp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, hz, Units.val_one, mul_one, langlandsConstant, nstar, delta]
  ring

end GL3LLC.CubicDeepStationary
