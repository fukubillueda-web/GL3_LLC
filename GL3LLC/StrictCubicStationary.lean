import GL3LLC.StrictCanonicalCorrection

/-!
# Strict normalized stationary comparison

Choose the canonical continuous correction once. At the normalized
quadratic restriction, the actual stationary phase cancels its inverse
at beta+c. This calculation applies to tame and wild twists.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries

namespace GL3LLC.StrictCubicKappa

open CubicInductionConstant CubicResidueData CubicDiscriminantCharacter
open CubicStationaryArithmetic ArtinTraceCharacter CubicDeepStationary
open StationaryActualBetaOrder ResidualCharThree ManuscriptCorrectionCharacter
open scoped CubicNormalOverfield

set_option maxHeartbeats 2000000 in
private theorem normalized_sum
    (F E : Type) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]
    [IsTopologicalRing F] [IsModuleTopology F E]
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w : ℕ) (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (xi : ContinuousQuasiChar E) (beta : E)
    (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (k : ContinuousQuasiChar E)
    (hphase : ∀ (d : ℕ) (c : F),
      ((d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) →
      ∀ (x : Eˣ), (x : E) = beta + algebraMap F E c →
      ∀ (q : E), q ∈ lattice E (-((w : ℤ) + d)) →
      (∀ y : E, y ∈ lattice E (statDepth m w d : ℤ) →
        (traceAddCharData F E psi).character (q * y) = psi.character (c * Algebra.norm F y)) →
      ((traceAddCharData F E psi).character (-(q ^ 2 / (2 * (x : E)))) : ℂ) = (k x : ℂ))
    (hxi : ∀ u : Eˣ, u ∈ unitFiltration E (jmin m w) →
      (xi * k) u = (traceAddCharData F E psi).character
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
      theta.character = (xi * k) * (nu.character * delta).compNorm ∧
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
  have hj' := (normalized_depth (d := d) hw hmw hm3w hprime).1
  obtain ⟨q, theta, x, a, hq, hdual, _, htheta, hcond, hx, ha, haord, hares, _, hvalue⟩ :=
    StationaryCubicManuscript.exists_cubic_stationary_sum_manuscript F E
      hdeg hram hres hchar m w d (by omega) hw (by omega) hprime pi hpi hderiv
      psi hpsi psiE hcE rfl (basePsi F psi hpsi) (extensionPsi F E hdeg hres psi hpsi)
      (commonResidue F E hdeg hres) (commonResidue_apply F E hdeg hres)
      (basePsi_normalization F psi hpsi) (extensionPsi_compat F E hdeg hres psi hpsi)
      (xi * k) (nu.character * delta) beta c hbeta hc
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
  have hcancel := hphase d c hc x hx q hq hdual
  change (psiE.character (-(q ^ 2 / (2 * (x : E)))) : ℂ) = (k x : ℂ) at hcancel
  rw [hvalue Gamma, hcancel, htX, ← hg]
  simp only [ContinuousQuasiChar.mul_apply, Units.val_mul, mul_inv, langlandsConstant,
    nstar, delta]
  have hk := (k x).ne_zero
  field_simp

set_option maxHeartbeats 3000000 in
/-- For the strict mixed-characteristic range, construct one correction
before choosing xi and nu. The quadratic restriction at jmin is exactly
the conclusion needed from strict parameter normalization. -/
theorem exists_strict_twisted_local_constant
    (F E : Type) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    [IsTopologicalRing F] [IsModuleTopology F E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w m : ℕ) (hw : 0 < w) (hmw : 2 * w < m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsiE : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (hnormF : ∀ z : ResidueField F,
      (psiF.character (teichmuller F z : F) : ℂ) = PsiF z)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
        (((w : ℤ) + 2) : WithTop ℤ))
    (a : ResidueField E) (ha : a ≠ 0)
    (hcompat : ∀ z : ResidueField F, absoluteTraceAddCharThree (ResidueField E) psi0
      (commonResidue F E hdeg hres z) = PsiF z) :
    letI := residueFieldFintype F
    let psiE := traceAddCharData F E psiF
    let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
    ∃ k : ContinuousQuasiChar E,
      StrictCubicKappa.Canonical F E hdeg hres w m psi0 psiF hcondF pi hpi a k ∧
      (∀ t : Fˣ, k (Units.map (algebraMap F E).toMonoidHom t) = 1) ∧
      k (normalizedBetaUnit E pi hpi a ha (m : ℤ)) = 1 ∧
      ∀ xi : ContinuousQuasiChar E,
      (∀ u : Eˣ, u ∈ unitFiltration E (jmin m w) →
        (xi * k) u = psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) →
      IsMultiplicativeConductor E (xi * k) (m - w + 1) ∧
      ∀ nu : LocalQuasiCharData F,
        let d := nu.conductor - 1
        let delta := discriminantDet F E
        ∃ (c : F) (theta : LocalQuasiCharData E) (x : Eˣ) (a : ringOfIntegers E),
          ((d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) ∧
          (∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
            nu.character u = psiF.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) ∧
          theta.character = (xi * k) * (nu.character * delta).compNorm ∧
          theta.conductor = S m d - w + 1 ∧
          (x : E) = beta + algebraMap F E c ∧
          (a : E) = (x : E) * (pi : E) ^ S m d ∧
          ord E (a : E) = 0 ∧ residueMap E a ≠ 0 ∧
          ∀ Gamma : AdmissibleGamma E theta psiE,
            (langlandsConstant F E psiF : ℂ) * deltaFinite theta psiE Gamma =
              (xi x : ℂ)⁻¹ * (nu.character (normUnits F E x) : ℂ)⁻¹ *
              (psiF.character (Algebra.trace F E beta + 3 * c) : ℂ) *
              (if Even (S m d) then CubicQuadraticGauss.G (ResidueField F)
                (basePsi F psiF hcondF) ((commonResidue F E hdeg hres).symm (residueMap E a))
               else 1) := by
  letI := residueFieldFintype F
  let psiE := traceAddCharData F E psiF
  have hcondE := CubicTraceImage.traceAddCharData_conductor F E hdeg hres w pi hpi
    hderiv psiF hcondF
  obtain ⟨hp, rho, hrho, W0, D, hnorm, hW, _, hD, hn, hkprec, hH, hHord, hkF, hkb, hphase⟩ :=
    exists_uniform_correction F E hdeg hres hchar e he h3F h3E w m hw hmw hm3w hprime
      PsiF hPsiF psi0 hPsiE psiF hcondF hnormF psiE hcondE rfl pi hpi hderiv
      a ha (commonResidue F E hdeg hres) (commonResidue_apply F E hdeg hres) hcompat
  let k := continuousKappa E (3 * e) (by omega) h3E pi hpi
    (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
    (CorrectionCharacter.actualNegativeCorrectionCoefficient (m : ℤ) a
      (StrictKappaTransportCompatibility.residueLaurentTransport (commonResidue F E hdeg hres)
        (StationaryFieldFormalEvaluation.dilateLaurentThree W0)) D)
    (3 * w - m) hn hkprec hH hHord
  refine ⟨k, ?_, hkF, hkb, ?_⟩
  · refine ⟨e, he, h3F, h3E, hp, hPsiE, hcondE, rho, hrho, W0, D, hnorm, ?_, hD,
      hn, hkprec, hH, hHord, rfl⟩
    have hP : PsiF = basePsi F psiF hcondF := by
      ext z
      exact (hnormF z).symm.trans (basePsi_normalization F psiF hcondF z)
    subst PsiF
    exact hW
  intro xi hxi
  have hbeta := teichmuller_uniformizer_zpow_order E m pi hpi a ha
  have hj : jmin m w ≤ (m + 1 - w) / 2 := by
    have hb := (normalized_depth (d := 0) hw hmw.le hm3w hprime).2.1
    omega
  refine ⟨inducing_conductor F E hdeg hres hchar m w (by omega) pi hpi hderiv
    psiF hcondF (xi * k) _ hbeta (fun u hu => hxi u (unitFiltration_antitone E hj hu)), ?_⟩
  intro nu
  exact normalized_sum F E hdeg hres hchar m w hw hmw.le hm3w hprime
    pi hpi hderiv psiF hcondF xi _ hbeta k hphase hxi nu

end GL3LLC.StrictCubicKappa
