import GL3LLC.StationaryCanonicalNormalizedCubic
import GL3LLC.StationaryActualKappaEvaluation
import GL3LLC.StationaryCanonicalCharacterNormalization

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryNormalizedCubicKappa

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

set_option maxHeartbeats 4000000 in
/-- The normalized cubic stationary identity for the actual principal
factor.  Both stationary branches and both denominator-order cases use
one base polynomial and its formal cube root.  The canonical base jet has
constant coefficient one under the manuscript residue normalization.
Neither a norm-dual coefficient nor a correction-character evaluation is
assumed: both are constructed from the displayed field data. -/
theorem exists_normalized_cubic_stationary_phase_eq_actual_kappa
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
      absoluteTraceAddCharThree (ResidueField E) psi0 (r z) = PsiF z) :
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
            (((unitGroupMulEquivRingOfIntegers E).symm u : unitGroup E) : Eˣ) : ℂ) := by
  dsimp only
  obtain ⟨hprec, rho, hrho, p, C, W0, D, A, Q, q_c,
      hnorm, hp, hp0, hbase, hC0, hCord, hC, hW, hD, hD0, hDord,
      hA0, hAord, hAcube, hQdef, hQord, hqc, hdual, hphase⟩ :=
    exists_canonical_normalized_cubic_stationary_identity_all_depths
      F E hdegree hres hchar e he h3F h3E w m d hw hmw hm3w hprime
      PsiF hPsiF psi0 hPsiE psiF hcondF psiE hcondE htrace pi hpi hderiv
      a ha c hc r hr hcompat
  have hWnorm : W0.coeff 0 = 1 := by
    rw [hW, finiteJet_coeff_zero]
    exact canonicalBaseJetAtRadius_zero_eq_one F e he h3F (corrR m w) hprec
      PsiF hPsiF psiF hcondF rho hrho hnormF
  have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
  have hram : ramificationIndex F E = 3 := by
    rw [hdegree, hres, mul_one] at hfund
    omega
  obtain ⟨e', delta, he', hdelta, _, hbound, _⟩ :=
    GL3LLC.CubicDifferent.cubic_different_norm_depth F E
      hdegree hres hchar (by norm_num) pi hpi
  have heq : e' = e := WithTop.coe_injective (he'.symm.trans h3F)
  have hdelt : delta = (w : ℤ) + 2 :=
    WithTop.coe_injective (hdelta.symm.trans hderiv)
  have hwE : (w : ℤ) ≤ 3 * e := by
    rw [heq, hdelt] at hbound
    omega
  have hclose : algebraMap F E (rho : F) / (pi : E) ^ 3 - 1 ∈
      lattice E (w : ℤ) := by
    rw [hnorm]
    exact norm_uniformizer_relative_error_mem_lattice F E hdegree hres hchar
      (by norm_num) pi hpi (w : ℤ) hderiv
  obtain ⟨hn, hkprec, hH, hHord, u, hu, hkappa⟩ :=
    exists_actual_principal_kappa_evaluation F E hram hres e he h3E
      w m d hmw hm3w hprime hwE psi0 pi hpi rho hrho hclose a ha c hc p hbase
      C A (residueLaurentTransport r (dilateLaurentThree W0)) D
      hC hA0 hAord hD0 hDord hAcube
  refine ⟨hprec, rho, hrho, p, C, W0, D, A, Q, q_c,
    hnorm, hp, hp0, hbase, hC0, hCord, hC, hW, hWnorm, hD, hD0, hDord,
    hA0, hAord, hAcube, hQdef, hQord, hqc, hdual,
    hn, hkprec, hH, hHord, u, hu, ?_⟩
  exact hphase.trans (congrArg (fun z : ℂˣ => (z : ℂ)) hkappa.symm)

end GL3LLC.StationaryNormalizedCubicKappa
