import GL3LLC.StationaryNormalizedCubicKappa
import GL3LLC.StationaryCubicSummation
import GL3LLC.StationaryActualBetaOrder
import GL3LLC.StrictStationaryCoordinates

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryNormalizedCubicLocalConstant

open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.ResidualCharThree
open GL3LLC.ManuscriptCorrectionCharacter
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StrictKappaTransportCompatibility
open GL3LLC.CubicStationaryArithmetic
open GL3LLC.StationaryNormUniformizerChoice
open GL3LLC.StationaryCanonicalNormalizedCubic
open GL3LLC.StationaryActualKappaEvaluation
open GL3LLC.StationaryCanonicalCharacterNormalization
open GL3LLC.StationaryNormalizedCubicKappa
open GL3LLC.StationaryCubicSummation
open GL3LLC.StationaryActualBetaOrder
open GL3LLC.StationaryGaussianFactor

/-- Agreement of two character-valued pairings on an entire lattice gives
its exact annihilator depth, without a bound on that lattice's depth. -/
theorem pairing_agreement_sub_mem_lattice
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (psiE : LocalAddCharData E) (w j : ℤ)
    (hcond : psiE.conductor = w - 1) (q q' : E)
    (hsame : ∀ y : E, y ∈ lattice E j →
      psiE.character (q' * y) = psiE.character (q * y)) :
    q' - q ∈ lattice E (1 - w - j) := by
  have hGamma : ord E (1 : E) = ((1 - w + psiE.conductor : ℤ) : WithTop ℤ) := by
    rw [hcond]
    simp
  apply (lamprechtAnnihilatorLeft E psiE
    (Γ := 1) (c := q' - q) (M := 1 - w) (r := j) hGamma).1
  intro y hy
  rw [div_one, sub_mul]
  change psiE.character.toAddChar (q' * y - q * y) = 1
  rw [AddChar.map_sub_eq_div]
  change psiE.character (q' * y) / psiE.character (q * y) = 1
  rw [hsame y hy]
  simp

/-- The negative stationary correction is independent of the chosen
norm-dual representative at every permitted stationary depth. -/
theorem negative_quadratic_phase_eq_of_pairing_agreement
    (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (psiE : LocalAddCharData E) (w d S j : ℤ)
    (hcond : psiE.conductor = w - 1) (q q' x : E)
    (hq : q ∈ lattice E (-(w + d)))
    (hq' : q' ∈ lattice E (-(w + d)))
    (hsame : ∀ y : E, y ∈ lattice E j →
      psiE.character (q' * y) = psiE.character (q * y))
    (hx : ord E x = ((-S : ℤ) : WithTop ℤ))
    (h2 : ord E (2 : E) = 0) (hj : j ≤ S - w - d) :
    psiE.character (-(q' ^ 2 / ((2 : E) * x))) =
      psiE.character (-(q ^ 2 / ((2 : E) * x))) := by
  have hdelta := pairing_agreement_sub_mem_lattice E psiE w j hcond q q' hsame
  have hphase := StrictStationaryCoordinates.strict_qc_quadratic_correction_independent
    E psiE w d S j hcond q q' x hq hq' hdelta hx h2 hj
  change psiE.character.toAddChar (-(q' ^ 2 / ((2 : E) * x))) =
    psiE.character.toAddChar (-(q ^ 2 / ((2 : E) * x)))
  rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv]
  exact congrArg Inv.inv hphase

set_option maxHeartbeats 4000000 in
/-- The actual finite local constant with the normalized cubic correction
character. All canonical jets, formal coordinates, principal unit, and
character data are constructed from the primitive field hypotheses. -/
theorem exists_normalized_cubic_local_constant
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
        (psiE.character (-(q_c ^ 2 / ((2 : E) * (beta + algebraMap F E c)))) : ℂ) =
          (kappaBeta E (3 * e) (mul_pos (by norm_num) he) h3E pi hpi
            (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
            (actualNegativeCorrectionCoefficient (m : ℤ) a
              (residueLaurentTransport r (dilateLaurentThree W0)) D)
            n hn hkprec hH hHord
            (((unitGroupMulEquivRingOfIntegers E).symm u : unitGroup E) : Eˣ) : ℂ) ∧
        ∃ (theta : LocalQuasiCharData E) (x : Eˣ),
          theta.character = chi * nu.compNorm ∧
          theta.conductor = nstar m w d + 1 ∧
          (x : E) = beta + algebraMap F E c ∧
          ∀ Gamma : AdmissibleGamma E theta psiE,
            deltaFinite theta psiE Gamma =
              (chi x : ℂ)⁻¹ * (nu (normUnits F E x) : ℂ)⁻¹ *
                (psiE.character (x : E) : ℂ) *
                stationaryGaussian E psiE pi (nstar m w d) (x : E) *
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
      hn, hkprec, hH, hHord, u, hu, hkappa⟩ :=
    exists_normalized_cubic_stationary_phase_eq_actual_kappa
      F E hdegree hres hchar e he h3F h3E w m d hw hmw hm3w hprime
      PsiF hPsiF psi0 hPsiE psiF hcondF hnormF psiE hcondE htrace
      pi hpi hderiv a ha c hc r hr hcompat
  have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
  have hram : ramificationIndex F E = 3 := by
    rw [hdegree, hres, mul_one] at hfund
    omega
  have hm : 0 < m := by omega
  have hbeta := teichmuller_uniformizer_zpow_order E m pi hpi a ha
  obtain ⟨qS, theta, x, hqS, hdualS, _, htheta, hcond, hx, hformula⟩ :=
    exists_cubic_stationary_sum F E hdegree hram hres hchar m w d hm hw hmw hprime
      pi hpi hderiv psiF hcondF psiE hcondE htrace chi nu
      ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))) c hbeta hc hchi hnu
  have hxord : ord E (x : E) = ((-(S m d : ℤ) : ℤ) : WithTop ℤ) := by
    rw [hx]
    simpa [StationaryActualDenominatorCompletion.actualStationaryXnu] using
      StationaryActualDenominatorCompletion.actualStationaryXnu_order
        F E m d hprime hram
        ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))) c hbeta hc
  have hj : (statDepth m w d : ℤ) ≤ (S m d : ℤ) - (w : ℤ) - d := by
    have hd := (stationary_basic (d := d) hm hw hmw hprime).1
    have hjNat : statDepth m w d ≤ kstar m w d := Nat.min_le_left _ _
    unfold nstar at hd
    unfold kstar at hjNat
    omega
  have hphase := negative_quadratic_phase_eq_of_pairing_agreement E psiE
    (w : ℤ) (d : ℤ) (S m d : ℤ) (statDepth m w d : ℤ) hcondE
    qK qS (x : E) hqK hqS
    (fun y hy => (hdualS y hy).trans (hdualK y hy).symm)
    hxord (ord_two_eq_zero_of_residue_char_three E) hj
  have hphaseK :
      (psiE.character (-(qS ^ 2 / ((2 : E) * (x : E)))) : ℂ) =
      (kappaBeta E (3 * e) (mul_pos (by norm_num) he) h3E pi hpi
        (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
        (actualNegativeCorrectionCoefficient (m : ℤ) a
          (residueLaurentTransport r (dilateLaurentThree W0)) D)
        (3 * w - m) hn hkprec hH hHord
        (((unitGroupMulEquivRingOfIntegers E).symm u : unitGroup E) : Eˣ) : ℂ) := by
    rw [hphase, hx]
    exact hkappa
  refine ⟨hprec, rho, hrho, p, C, W0, D, A, Q, qK,
    hnorm, hp, hp0, hbase, hC0, hCord, hC, hW, hWnorm, hD, hD0, hDord,
    hA0, hAord, hAcube, hQdef, hQord, hqK, hdualK,
    hn, hkprec, hH, hHord, u, hu, hkappa,
    theta, x, htheta, hcond, hx, ?_⟩
  intro Gamma
  rw [hformula Gamma, hphaseK]

end GL3LLC.StationaryNormalizedCubicLocalConstant
