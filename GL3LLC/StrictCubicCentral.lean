import GL3LLC.StrictCubicStationary

/-!
# Central expressions for strict normalized data

The strict correction is chosen before either character. The two formulas
have the same form as in the deep range, including the cube of the
rank-one local constant in the scalar range.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StrictCubicKappa

open CubicInductionConstant CubicResidueData CubicStationaryArithmetic
open ArtinTraceCharacter CubicDeepStationary ResidualCharThree
open ManuscriptCorrectionCharacter StationaryActualBetaOrder CubicTwistResidue

set_option maxHeartbeats 1500000 in
theorem exists_strict_central_formulas
    (F E : Type) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    [IsTopologicalRing F] [IsModuleTopology F E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w m : ℕ) (hmw : 2 * w < m) (hm3w : m < 3 * w) (hprime : ¬ 3 ∣ m)
    (psi0 : FiniteAddChar (ZMod 3))
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
        (((w : ℤ) + 2) : WithTop ℤ))
    (a : ResidueField E) (ha : a ≠ 0)
    (hcompat : ∀ z : ResidueField F, absoluteTraceAddCharThree (ResidueField E) psi0
      (commonResidue F E hdeg hres z) = basePsi F psi hpsi z) :
    letI := residueFieldFintype F
    let psiE := traceAddCharData F E psi
    let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
    ∃ k : ContinuousQuasiChar E,
      StrictCubicKappa.Canonical F E hdeg hres w m psi0 psi hpsi pi hpi a k ∧
      (∀ t : Fˣ, k (Units.map (algebraMap F E).toMonoidHom t) = 1) ∧
      k (normalizedBetaUnit E pi hpi a ha (m : ℤ)) = 1 ∧
      ∀ xi : ContinuousQuasiChar E,
      (∀ u : Eˣ, u ∈ unitFiltration E (jmin m w) →
        (xi * k) u = psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) →
      IsMultiplicativeConductor E (xi * k) (m - w + 1) ∧
      ∀ nu : LocalQuasiCharData F,
        let d := nu.conductor - 1
        let delta := discriminantDet F E
        ∃ (c : F) (theta : LocalQuasiCharData E) (x : Eˣ),
          ((d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) ∧
          (∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
            nu.character u = psi.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) ∧
          (∀ u : Fˣ, u ∈ unitFiltration F (d / 2 + 1) →
            nu.character u = psi.character (c * ((u : F) - 1))) ∧
          theta.character = (xi * k) * (nu.character * delta).compNorm ∧
          theta.conductor = S m d - w + 1 ∧
          (x : E) = beta + algebraMap F E c ∧
          (3 * d < m → ∀ Gamma : AdmissibleGamma E theta psiE,
            (langlandsConstant F E psi : ℂ) * deltaFinite theta psiE Gamma =
              (xi x : ℂ)⁻¹ * (nu.character (normUnits F E x) : ℂ)⁻¹ *
              (psi.character (Algebra.trace F E beta + 3 * c) : ℂ) *
              (if Even m then CubicQuadraticGauss.G (ResidueField F)
                (basePsi F psi hpsi) ((commonResidue F E hdeg hres).symm
                  a) else 1)) ∧
          (m < 3 * d → ∃ u : Fˣ, (u : F) = c ∧
            ∀ (Gamma : AdmissibleGamma E theta psiE) (GammaF : AdmissibleGamma F nu psi),
              (langlandsConstant F E psi : ℂ) * deltaFinite theta psiE Gamma =
                (xi x : ℂ)⁻¹ * (psi.character (Algebra.trace F E beta) : ℂ) *
                  (nu.character (normUnits F E x / u ^ 3) : ℂ)⁻¹ *
                  deltaFinite nu psi GammaF ^ 3) := by
  letI := residueFieldFintype F
  let beta := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
  have hw : 0 < w := by omega
  obtain ⟨e, d, h3F, hd, _, hbound, _⟩ :=
    CubicDifferent.cubic_different_norm_depth F E hdeg hres hchar (by norm_num) pi hpi
  have hdiff : d = (w : ℤ) + 2 := WithTop.coe_injective (hd.symm.trans hderiv)
  have he : 0 < e := by omega
  have h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ) := by
    have h := ord_algebraMap F E (3 : F)
    rw [map_ofNat, h3F, ramification_three F E hdeg hres, ← WithTop.coe_nsmul] at h
    simpa [nsmul_eq_mul] using h
  have hPsiE : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1 := by
    intro h
    apply basePsi_ne_one F psi hpsi
    ext z
    rw [← hcompat, h]
    rfl
  obtain ⟨k, hk, hkF, hkb, hcalc⟩ :=
    exists_strict_twisted_local_constant F E hdeg hres hchar e he h3F h3E
      w m hw hmw hm3w hprime (basePsi F psi hpsi) (basePsi_ne_one F psi hpsi)
      psi0 hPsiE psi hpsi (basePsi_normalization F psi hpsi) pi hpi hderiv a ha hcompat
  refine ⟨k, hk, hkF, hkb, ?_⟩
  intro xi hxi
  obtain ⟨hcond, hsum⟩ := hcalc xi hxi
  refine ⟨hcond, ?_⟩
  intro nu
  have hbeta := teichmuller_uniformizer_zpow_order E m pi hpi a ha
  have hlead : leadingUnit E pi hpi m beta hbeta = teichmuller E a := by
    apply Subtype.ext
    change (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) * (pi : E) ^ m = _
    rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hpi.ne_zero), mul_one]
  have hval := central_formulas_of_stationary F E hdeg hres hchar m w pi hpi hderiv
    psi hpsi xi beta hbeta (xi * k) nu (hsum nu)
  simpa only [hlead, residueMap_teichmuller] using hval

end GL3LLC.StrictCubicKappa
