import GL3LLC.StationaryActualNormalizedCubic
import GL3LLC.StationaryCanonicalFormalData
import GL3LLC.StationaryAboveDepthActual
import GL3LLC.MixedStrictStationaryQC
import GL3LLC.StationaryFieldFormalBridge

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryCanonicalNormalizedCubic

open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.ResidualCharThree
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StrictKappaTransportCompatibility
open GL3LLC.CubicStationaryArithmetic
open GL3LLC.StationaryQuadraticFormalDepth
open GL3LLC.StationaryBaseDenominatorCoordinate
open GL3LLC.StationaryNormUniformizerChoice
open GL3LLC.StationaryCanonicalFormalData
open GL3LLC.MixedStrictStationaryQC
open GL3LLC.StationaryFieldFormalBridge
open GL3LLC.StationaryActualNormalizedCubic
open GL3LLC.StationaryAboveDepthActual

set_option maxHeartbeats 4000000 in
/-- Construct the norm-dual coefficient and canonical finite models in both
stationary branches, then evaluate the quadratic phase at the actual
denominator.  The same base polynomial determines both the approximation
to `c` and the formal cube `C^3`.  The character compatibility and the actual
derivative order remain the primitive field data. -/
theorem exists_canonical_normalized_cubic_stationary_identity_all_depths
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
      D = shiftedFiniteJet (w : ℤ) R (canonicalExtensionJet
        E e he h3E w R hprec (absoluteTraceAddCharThree (ResidueField E) psi0)
          hPsiE psiE hcondE pi hpi) ∧
      D ≠ 0 ∧ D.order = (w : ℤ) ∧
      A ≠ 0 ∧ A.order = 0 ∧
      A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0) ∧
      Q = C * A / D ∧ Q.order = -((w + d : ℕ) : ℤ) ∧
      q_c ∈ lattice E (-((w : ℤ) + d)) ∧
      (∀ x : E, x ∈ lattice E (j : ℤ) →
        psiE.character (q_c * x) = psiF.character (c * Algebra.norm F x)) ∧
      (psiE.character (-(q_c ^ 2 /
        ((2 : E) * ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
          algebraMap F E c)))) : ℂ) =
        (correctionValue (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
          (actualNegativeCorrectionCoefficient (m : ℤ) a
            (residueLaurentTransport r (dilateLaurentThree W0)) D)
          (phase (m : ℤ) a C) : ℂ) := by
  dsimp only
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
  have hprec := canonical_stationary_coordinate_precision hw hmw hm3w hprime e hwE
  have hRceil := corrR_lt_ceil_third hw hmw hm3w hprime
  have hRw : corrR m w < w := by omega
  obtain ⟨rho, p, C, hnorm, hrho, hp, hp0, hbase, hC0, hCord, hC, _⟩ :=
    exists_norm_denominator_coordinate F E hdegree hres hchar e he h3F h3E
      (corrR m w) m d (S m d) w hprec (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      hRw pi hpi hderiv a c hc
  obtain ⟨W0, D, A, Q, hW, hD, hD0, hDord, hA0, hAord, hAcube, hQdef, hDQ, hQord⟩ :=
    exists_canonical_formal_data F E (inferInstance : CharP (ResidueField E) 3)
      e he h3F h3E w d (corrR m w) hprec PsiF hPsiF
      (absoluteTraceAddCharThree (ResidueField E) psi0) hPsiE
      psiF hcondF psiE hcondE rho hrho pi hpi r C hC0 hCord
  by_cases hjlow : statDepth m w d ≤ d
  · obtain ⟨_, hgap, hjPhase, hR⟩ :=
      canonical_stationary_coordinate_bounds hw hmw hm3w hprime hjlow
    obtain ⟨q_c, hqc, hdual⟩ := exists_strict_qc_separable
      F E hw hmw hm3w hprime hjlow hdegree hres
      psiF hcondF psiE hcondE c hc pi hpi ((w : ℤ) + 2) rfl hderiv
    have hqc_mem : q_c ∈
        lattice E ((1 - (w : ℤ)) - (((d + 1 : ℕ) : ℤ))) := by
      have hdepth : ((1 - (w : ℤ)) - (((d + 1 : ℕ) : ℤ))) =
          -((w : ℤ) + d) := by omega
      rw [hdepth]
      exact hqc
    have hcertificate := trace_character_certificate_of_norm_dual
      F E psiF psiE htrace q_c c
      (lattice E (statDepth m w d : ℤ) : Set E) hdual
    have hclose : algebraMap F E (rho : F) / (pi : E) ^ 3 - 1 ∈
        lattice E (w : ℤ) := by
      rw [hnorm]
      exact norm_uniformizer_relative_error_mem_lattice F E hdegree hres hchar
        (by norm_num) pi hpi (w : ℤ) hderiv
    refine ⟨hprec, rho, hrho, p, C, W0, D, A, Q, q_c,
      hnorm, hp, hp0, hbase, hC0, hCord, hC, hW, hD, hD0, hDord,
      hA0, hAord, hAcube, hQdef, hQord, hqc, hdual, ?_⟩
    exact normalized_cubic_stationary_phase_eq_correctionValue_at_actual_denominator
      F E hdegree hram hres e he h3F h3E
      w m d (statDepth m w d) (corrR m w) hprime hjlow hprec hR hjPhase hRw hgap
      PsiF hPsiF psi0 hPsiE psiF hcondF psiE hcondE htrace
      rho hrho pi hpi hnorm hclose a ha c hc p hbase W0 D Q C A
      (residueLaurentTransport r (dilateLaurentThree W0)) hQord hD0 hD hW
      r hr hcompat hDQ hC hAcube rfl q_c
      (lattice E (statDepth m w d : ℤ) : Set E) (fun _ hx => hx)
      hcertificate hqc_mem
  · have hdj : d < statDepth m w d := by omega
    obtain ⟨hqc, hdual, _, hidentity⟩ :=
      zero_qc_actual_stationary_identity_above_depth
        F E hres psiF hcondF psiE psi0 w m d hprime hdj pi a ha c hc
        A (residueLaurentTransport r (dilateLaurentThree W0)) C D
        hA0 hC0 hD0 hAord hCord hDord hAcube
    exact ⟨hprec, rho, hrho, p, C, W0, D, A, Q, 0,
      hnorm, hp, hp0, hbase, hC0, hCord, hC, hW, hD, hD0, hDord,
      hA0, hAord, hAcube, hQdef, hQord, hqc, hdual, hidentity⟩

/-- Compatibility entry point for the low stationary branch. -/
theorem exists_canonical_normalized_cubic_stationary_identity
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
    (hprime : ¬ 3 ∣ m) (hjlow : statDepth m w d ≤ d)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsiE : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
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
      D = shiftedFiniteJet (w : ℤ) R (canonicalExtensionJet
        E e he h3E w R hprec (absoluteTraceAddCharThree (ResidueField E) psi0)
          hPsiE psiE hcondE pi hpi) ∧
      D ≠ 0 ∧ D.order = (w : ℤ) ∧
      A ≠ 0 ∧ A.order = 0 ∧
      A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0) ∧
      Q = C * A / D ∧ Q.order = -((w + d : ℕ) : ℤ) ∧
      q_c ∈ lattice E (-((w : ℤ) + d)) ∧
      (∀ x : E, x ∈ lattice E (j : ℤ) →
        psiE.character (q_c * x) = psiF.character (c * Algebra.norm F x)) ∧
      (psiE.character (-(q_c ^ 2 /
        ((2 : E) * ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
          algebraMap F E c)))) : ℂ) =
        (correctionValue (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
          (actualNegativeCorrectionCoefficient (m : ℤ) a
            (residueLaurentTransport r (dilateLaurentThree W0)) D)
          (phase (m : ℤ) a C) : ℂ) := by
  have _ := hjlow
  exact exists_canonical_normalized_cubic_stationary_identity_all_depths
    F E hdegree hres hchar e he h3F h3E w m d hw hmw hm3w hprime
    PsiF hPsiF psi0 hPsiE psiF hcondF psiE hcondE htrace pi hpi hderiv
    a ha c hc r hr hcompat

end GL3LLC.StationaryCanonicalNormalizedCubic
