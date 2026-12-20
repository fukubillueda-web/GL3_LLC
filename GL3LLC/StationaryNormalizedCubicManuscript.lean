import GL3LLC.StationaryNormalizedCubicLocalConstant
import GL3LLC.StationaryManuscriptGaussian

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryNormalizedCubicManuscript

open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.ResidualCharThree
open GL3LLC.ManuscriptCorrectionCharacter
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StrictKappaTransportCompatibility
open GL3LLC.CubicStationaryArithmetic
open GL3LLC.StationaryCanonicalNormalizedCubic
open GL3LLC.StationaryActualKappaEvaluation
open GL3LLC.StationaryActualBetaOrder
open GL3LLC.StationaryCanonicalCharacterNormalization
open GL3LLC.StationaryNormalizedCubicLocalConstant
open GL3LLC.StationaryLeadingTrace
open GL3LLC.StationaryManuscriptGaussian

set_option maxHeartbeats 4000000 in
/-- The normalized cubic manuscript formula for the actual finite local
constant. Its Gaussian uses the actual derivative residue and leading
unit, and its correction is the actual normalized cubic character.
All canonical formal coordinates and character data are constructed. -/
theorem exists_normalized_cubic_manuscript_local_constant
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    [IsTopologicalRing F] [IsModuleTopology F E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    (hdegree : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w m d : ℕ) (hw : 0 < w) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsiE : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (hnormF : ∀ z : ResidueField F,
      (psiF.character (teichmuller F z : F) : ℂ) = PsiF z)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (htrace : psiE.character = psiF.character.compTrace)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
        (((w : ℤ) + 2) : WithTop ℤ))
    (a : ResidueField E) (ha : a ≠ 0)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F,
      absoluteTraceAddCharThree (ResidueField E) psi0 (r z) = PsiF z)
    (chi : ContinuousQuasiChar E) (nu : ContinuousQuasiChar F)
    (hchi : ∀ u : Eˣ, u ∈ unitFiltration E (statDepth m w d) →
      chi u = psiE.character
        (((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))) *
          ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2)))
    (hnu : ∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
      nu u = psiF.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) :
    let R := corrR m w
    let j := statDepth m w d
    let n := 3 * w - m
    let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
    ∃ (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
      (rho : ringOfIntegers F)
      (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
      (p : Polynomial (ResidueField F)) (C : (ResidueField E)⸨X⸩)
      (W0 : (ResidueField F)⸨X⸩) (D A Q : (ResidueField E)⸨X⸩) (q_c : E),
      (rho : F) = Algebra.norm F (pi : E) ∧
      p.natDegree < R + 1 ∧ p.coeff 0 ≠ 0 ∧
      c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) / (rho : F) ^ d ∈
        lattice F (((R + 1 : ℕ) : ℤ) - d) ∧
      C ≠ 0 ∧ C.order = -(d : ℤ) ∧
      C ^ 3 = ∑ i : Fin (R + 1),
        HahnSeries.single (3 * ((i.val : ℤ) - d))
          (extensionResidueMap F E (p.coeff i.val)) ∧
      W0 = finiteJet R (canonicalBaseJetAtRadius
        F e he h3F R hprec PsiF hPsiF psiF hcondF rho hrho) ∧
      W0.coeff 0 = 1 ∧
      D = shiftedFiniteJet (w : ℤ) R (canonicalExtensionJet
        E e he h3E w R hprec (absoluteTraceAddCharThree (ResidueField E) psi0)
          hPsiE psiE hcondE pi hpi) ∧
      D ≠ 0 ∧ D.order = (w : ℤ) ∧ A ≠ 0 ∧ A.order = 0 ∧
      A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0) ∧
      Q = C * A / D ∧ Q.order = -((w + d : ℕ) : ℤ) ∧
      q_c ∈ lattice E (-((w : ℤ) + d)) ∧
      (∀ x : E, x ∈ lattice E (j : ℤ) →
        psiE.character (q_c * x) = psiF.character (c * Algebra.norm F x)) ∧
      ∃ (hn : 0 < n) (hkprec : ((n + 1 : ℕ) : ℤ) ≤ 3 * e)
        (hH : actualNegativeCorrectionCoefficient (m : ℤ) a
          (residueLaurentTransport r (dilateLaurentThree W0)) D ≠ 0)
        (hHord : (actualNegativeCorrectionCoefficient (m : ℤ) a
          (residueLaurentTransport r (dilateLaurentThree W0)) D).order = -(n : ℤ))
        (u : (ringOfIntegers E)ˣ),
        ((u : ringOfIntegers E) : E) =
          (if 3 * d < m then 1 + algebraMap F E c / beta
           else 1 + beta / algebraMap F E c) ∧
        ∃ (theta : LocalQuasiCharData E) (x : Eˣ),
          theta.character = chi * nu.compNorm ∧
          theta.conductor = nstar m w d + 1 ∧
          (x : E) = beta + algebraMap F E c ∧
          ∃ aLeading : ringOfIntegers E,
            (aLeading : E) = (x : E) * (pi : E) ^ (S m d) ∧
            ord E (aLeading : E) = 0 ∧ residueMap E aLeading ≠ 0 ∧
            leadingDerivativeResidue F E w pi hpi hderiv ≠ 0 ∧
            ∀ Gamma : AdmissibleGamma E theta psiE,
            deltaFinite theta psiE Gamma =
              (chi x : ℂ)⁻¹ * (nu (normUnits F E x) : ℂ)⁻¹ *
                (psiE.character (x : E) : ℂ) *
                manuscriptGaussian E (absoluteTraceAddCharThree (ResidueField E) psi0)
                  (leadingDerivativeResidue F E w pi hpi hderiv)
                  (residueMap E aLeading) (nstar m w d) *
                (kappaBeta E (3 * e) (mul_pos (by norm_num) he) h3E pi hpi
                  (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
                  (actualNegativeCorrectionCoefficient (m : ℤ) a
                    (residueLaurentTransport r (dilateLaurentThree W0)) D)
                  n hn hkprec hH hHord
                  (((unitGroupMulEquivRingOfIntegers E).symm u : unitGroup E) : Eˣ) : ℂ) := by
  dsimp only
  obtain ⟨hprec, rho, hrho, p, C, W0, D, A, Q, qK,
      hnorm, hp, hp0, hbase, hC0, hCord, hC, hW, hWnorm, hD, hD0, hDord,
      hA0, hAord, hAcube, hQdef, hQord, hqK, hdualK,
      hn, hkprec, hH, hHord, u, hu, _,
      theta, x, htheta, hcond, hx, hformula⟩ :=
    exists_normalized_cubic_local_constant
      F E hdegree hres hchar e he h3F h3E w m d hw hmw hm3w hprime
      PsiF hPsiF psi0 hPsiE psiF hcondF hnormF psiE hcondE htrace
      pi hpi hderiv a ha c hc r hr hcompat chi nu hchi hnu
  have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
  have hram : ramificationIndex F E = 3 := by
    rw [hdegree, hres, mul_one] at hfund
    omega
  have hbeta := teichmuller_uniformizer_zpow_order E m pi hpi a ha
  have hxord : ord E (x : E) = ((-(S m d : ℤ)) : WithTop ℤ) := by
    rw [hx]
    exact StationaryActualDenominatorCompletion.actualStationaryXnu_order
      F E m d hprime hram
      ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))) c hbeta hc
  have hSw : w ≤ S m d := by unfold S; omega
  obtain ⟨aLeading, haLeading, hLeadingOrd, hLeading0, hDeriv0, hGauss⟩ :=
    exists_stationaryGaussian_eq_manuscript F E hdegree hram hres hchar
      w (S m d) hSw pi hpi hderiv psiF hcondF psiE hcondE htrace
      PsiF (absoluteTraceAddCharThree (ResidueField E) psi0) r hr hnormF hcompat
      (x : E) hxord
  refine ⟨hprec, rho, hrho, p, C, W0, D, A, Q, qK,
    hnorm, hp, hp0, hbase, hC0, hCord, hC, hW, hWnorm, hD, hD0, hDord,
    hA0, hAord, hAcube, hQdef, hQord, hqK, hdualK,
    hn, hkprec, hH, hHord, u, hu,
    theta, x, htheta, hcond, hx,
    aLeading, haLeading, hLeadingOrd, hLeading0, hDeriv0, ?_⟩
  intro Gamma
  rw [hformula Gamma]
  simp only [nstar]
  rw [hGauss]

end GL3LLC.StationaryNormalizedCubicManuscript
