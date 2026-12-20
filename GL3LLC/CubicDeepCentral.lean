import GL3LLC.CubicScalarTwist

/-!
# The two central-value expressions in the deep separable comparison

This proves the reduction of the induction-side product to the explicit
right sides of eq:general-automorphic-core and eq:general-automorphic-scalar
at the central point. The comparison with actual GL₃ epsilon factors is
a separate step.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicDeepStationary

open CubicInductionConstant CubicResidueData CubicTwistResidue
open CubicStationaryArithmetic ArtinTraceCharacter

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The deep quadratic restriction gives the exact conductor on E. -/
theorem inducing_conductor
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w : ℕ) (hm : w < m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (xi : ContinuousQuasiChar E) (beta : E)
    (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (hxi : ∀ u : Eˣ, u ∈ unitFiltration E ((m + 1 - w) / 2) →
      xi u = (traceAddCharData F E psi).character
        (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) :
    IsMultiplicativeConductor E xi (m - w + 1) := by
  let psiE := traceAddCharData F E psi
  have hcond : psiE.conductor = (w : ℤ) - 1 :=
    CubicTraceImage.traceAddCharData_conductor F E hdeg hres w pi hpi hderiv psi hpsi
  have h2 : ord F (2 : F) = 0 :=
    ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
      (by rw [hchar]; norm_num)
  have h2E : ord E (2 : E) = 0 := by
    simpa only [map_ofNat, h2, nsmul_zero] using ord_algebraMap F E (2 : F)
  refine StationaryQuadraticConductor.conductor_of_quadratic_linearization
    E xi psiE.character psiE.conductor psiE.isConductor (m - w) ((m + 1 - w) / 2)
    (by omega) (by omega) beta ?_ h2E hxi
  have heq : (((m - w + 1 : ℕ) : ℤ) + psiE.conductor) = (m : ℤ) := by omega
  rw [hbeta]
  exact congrArg (fun z : ℤ => -(z : WithTop ℤ)) heq.symm

set_option maxHeartbeats 1000000 in
/-- Split the common stationary expression into the two manuscript
formulas. The inducing character chi may include a correction that has
already cancelled in the value of the local constant. -/
theorem central_formulas_of_stationary
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w : ℕ)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (xi : ContinuousQuasiChar E) (beta : E)
    (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (chi : ContinuousQuasiChar E) (nu : LocalQuasiCharData F) :
    letI := residueFieldFintype F
    let d := nu.conductor - 1
    let delta := discriminantDet F E
    let psiE := traceAddCharData F E psi
    (∃ (c : F) (theta : LocalQuasiCharData E) (x : Eˣ) (a : ringOfIntegers E),
      ((d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) ∧
      (∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
        nu.character u = psi.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) ∧
      theta.character = chi * (nu.character * delta).compNorm ∧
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
           else 1)) →
    ∃ (c : F) (theta : LocalQuasiCharData E) (x : Eˣ),
      ((d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) ∧
      (∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
        nu.character u = psi.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) ∧
      (∀ u : Fˣ, u ∈ unitFiltration F (d / 2 + 1) →
        nu.character u = psi.character (c * ((u : F) - 1))) ∧
      theta.character = chi * (nu.character * delta).compNorm ∧
      theta.conductor = S m d - w + 1 ∧
      (x : E) = beta + algebraMap F E c ∧
      (3 * d < m → ∀ Gamma : AdmissibleGamma E theta psiE,
        (langlandsConstant F E psi : ℂ) * deltaFinite theta psiE Gamma =
          (xi x : ℂ)⁻¹ * (nu.character (normUnits F E x) : ℂ)⁻¹ *
          (psi.character (Algebra.trace F E beta + 3 * c) : ℂ) *
          (if Even m then CubicQuadraticGauss.G (ResidueField F)
            (basePsi F psi hpsi) ((commonResidue F E hdeg hres).symm
              (residueMap E (leadingUnit E pi hpi m beta hbeta))) else 1)) ∧
      (m < 3 * d → ∃ u : Fˣ, (u : F) = c ∧
        ∀ (Gamma : AdmissibleGamma E theta psiE) (GammaF : AdmissibleGamma F nu psi),
          (langlandsConstant F E psi : ℂ) * deltaFinite theta psiE Gamma =
            (xi x : ℂ)⁻¹ * (psi.character (Algebra.trace F E beta) : ℂ) *
              (nu.character (normUnits F E x / u ^ 3) : ℂ)⁻¹ *
              deltaFinite nu psi GammaF ^ 3) := by
  letI := residueFieldFintype F
  let d := nu.conductor - 1
  dsimp only
  rintro ⟨c, theta, x, a, hc, hnu, htheta, hcond, hx, ha, _, _, hval⟩
  rw [hx] at ha
  refine ⟨c, theta, x, hc, hnu, ?_, htheta, hcond, hx, ?_, ?_⟩
  · rcases hc with ⟨hd, rfl⟩ | ⟨hd, hord⟩
    · simpa only [hd, Nat.zero_div, zero_mul] using hnu
    · have h2 : ord F (2 : F) = 0 :=
        ord_natCast_eq_zero_of_lt_residueCharacteristic F (by norm_num)
          (by rw [hchar]; norm_num)
      have horder : ord F c = ((-((nu.conductor : ℤ) + psi.conductor)) : WithTop ℤ) := by
        rw [hord, hpsi]
        norm_cast
        omega
      exact StationaryQuadraticConductor.quadratic_linearization_restrict
        F nu.character psi.character psi.conductor psi.isConductor nu.conductor
        (d / 3 + 1) (d / 2 + 1) (by omega) (by omega) (by omega) c horder h2 hnu
  · intro hlt Gamma
    have ha' := leading_residue_core F E (ramification_three F E hdeg hres)
      m d hlt pi hpi beta hbeta c hc a ha
    have hS : S m d = m := max_eq_left hlt.le
    rw [hval Gamma, ha', hS]
  · intro hlt
    rcases hc with ⟨hd, _⟩ | ⟨hd, hord⟩
    · omega
    let u := Units.mk0 c ((ord_ne_top_iff F).mp (by rw [hord]; simp))
    refine ⟨u, rfl, ?_⟩
    intro Gamma GammaF
    have ha' := leading_residue_scalar F E hdeg hres hchar m d w hlt
      pi hpi hderiv beta hbeta c hord a ha
    have hpiF : (ValuativeRel.valuation F).IsUniformizer (integralNorm F E pi : F) := by
      rw [coe_integralNorm]
      exact CubicNormResidue.norm_uniformizer F E hres _ hpi
    have hscalar := CubicScalarTwist.scalar_identity F hchar psi hpsi nu d hd
      (by omega) u hord hnu (integralNorm F E pi) hpiF
      (Algebra.trace F E beta) (normUnits F E x) GammaF
    have hS : S m d = 3 * d := max_eq_right hlt.le
    rw [hval Gamma, ha', hS]
    simpa only [← mul_assoc, u, Units.val_mk0] using
      congrArg (fun z : ℂ => (xi x : ℂ)⁻¹ * z) hscalar

variable [IsTopologicalRing F] [IsModuleTopology F E]

set_option maxHeartbeats 1000000 in
/-- Both branch expressions use the same constructed coefficient and the
same twisted character. In the scalar branch the rank-one factor is the
actual finite local constant of nu, cubed. -/
theorem exists_deep_central_formulas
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
    IsMultiplicativeConductor E xi (m - w + 1) ∧
    ∃ (c : F) (theta : LocalQuasiCharData E) (x : Eˣ),
      ((d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) ∧
      (∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
        nu.character u = psi.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) ∧
      (∀ u : Fˣ, u ∈ unitFiltration F (d / 2 + 1) →
        nu.character u = psi.character (c * ((u : F) - 1))) ∧
      theta.character = xi * (nu.character * delta).compNorm ∧
      theta.conductor = S m d - w + 1 ∧
      (x : E) = beta + algebraMap F E c ∧
      (3 * d < m → ∀ Gamma : AdmissibleGamma E theta psiE,
        (langlandsConstant F E psi : ℂ) * deltaFinite theta psiE Gamma =
          (xi x : ℂ)⁻¹ * (nu.character (normUnits F E x) : ℂ)⁻¹ *
          (psi.character (Algebra.trace F E beta + 3 * c) : ℂ) *
          (if Even m then CubicQuadraticGauss.G (ResidueField F)
            (basePsi F psi hpsi) ((commonResidue F E hdeg hres).symm
              (residueMap E (leadingUnit E pi hpi m beta hbeta))) else 1)) ∧
      (m < 3 * d → ∃ u : Fˣ, (u : F) = c ∧
        ∀ (Gamma : AdmissibleGamma E theta psiE) (GammaF : AdmissibleGamma F nu psi),
          (langlandsConstant F E psi : ℂ) * deltaFinite theta psiE Gamma =
            (xi x : ℂ)⁻¹ * (psi.character (Algebra.trace F E beta) : ℂ) *
              (nu.character (normUnits F E x / u ^ 3) : ℂ)⁻¹ *
              deltaFinite nu psi GammaF ^ 3) := by
  letI := residueFieldFintype F
  let d := nu.conductor - 1
  refine ⟨inducing_conductor F E hdeg hres hchar m w (by omega) pi hpi hderiv
    psi hpsi xi beta hbeta hxi, ?_⟩
  exact central_formulas_of_stationary F E hdeg hres hchar m w pi hpi hderiv
    psi hpsi xi beta hbeta xi nu (exists_deep_twisted_local_constant F E
      hdeg hres hchar m w hw hdeep hprime pi hpi hderiv psi hpsi xi beta hbeta hxi nu)

end GL3LLC.CubicDeepStationary
