import GL3LLC.StationaryActualQuadraticEvaluation
import GL3LLC.StationarySharedCoefficientModel
import GL3LLC.StationaryNormalizedCubicFinalCompletion

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryActualNormalizedCubic

open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.ResidualCharThree
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationarySharedCoefficientModel
open GL3LLC.StrictKappaTransportCompatibility
open GL3LLC.StationaryActualQuadraticEvaluation
open GL3LLC.StationaryActualBetaOrder
open GL3LLC.StationaryCorrection
open GL3LLC.StationaryNormalizedCubicFinalCompletion
open GL3LLC.CubicStationaryArithmetic

set_option maxHeartbeats 4000000 in
/-- Normalized cubic stationary phase for the actual denominator `beta+c`.
The base coefficient model and the denominator cube use the same polynomial.
No denominator coordinate or quadratic-phase coordinate is an input. -/
theorem normalized_cubic_stationary_phase_eq_correctionValue_at_actual_denominator
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [IsTopologicalRing F] [IsModuleTopology F E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    (hdeg : Module.finrank F E = 3)
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w m d j R : ℕ) (hprime : ¬ 3 ∣ m) (hjd : j ≤ d)
    (hprec : ((R + 1 : ℕ) : ℤ) ≤ e) (hR : d - j ≤ R)
    (hjPhase : j + w + d ≤ S m d) (hRw : R < w)
    (hgap : w + 2 * d ≤ R + S m d)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsiE : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (htrace : psiE.character = psiF.character.compTrace)
    (rhoF : ringOfIntegers F)
    (hrhoF : (ValuativeRel.valuation F).IsUniformizer (rhoF : F))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hnormrho : (rhoF : F) = Algebra.norm F (pi : E))
    (hclose : algebraMap F E (rhoF : F) / (pi : E) ^ 3 - 1 ∈
      lattice E (w : ℤ))
    (a : ResidueField E) (ha : a ≠ 0)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (p : Polynomial (ResidueField F))
    (hbase : c - (ringPolynomialOfPolynomial F (R + 1) rhoF p : F) /
        (rhoF : F) ^ d ∈ lattice F (((R + 1 : ℕ) : ℤ) - d))
    (W0 : (ResidueField F)⸨X⸩)
    (D Q C A W : (ResidueField E)⸨X⸩)
    (hQord : Q.order = -((w + d : ℕ) : ℤ))
    (hDne : D ≠ 0)
    (hDcoord : D = shiftedFiniteJet (w : ℤ) R
      (canonicalExtensionJet E e he h3E w R hprec
        (absoluteTraceAddCharThree (ResidueField E) psi0) hPsiE
        psiE hcondE pi hpi))
    (hW : W0 = finiteJet R
      (canonicalBaseJetAtRadius F e he h3F R hprec
        PsiF hPsiF psiF hcondF rhoF hrhoF))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F,
      absoluteTraceAddCharThree (ResidueField E) psi0 (r z) = PsiF z)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 = ∑ i : Fin (R + 1),
      HahnSeries.single (3 * ((i.val : ℤ) - d))
        (extensionResidueMap F E (p.coeff i.val)))
    (hA : A ^ 3 = residueLaurentTransport r (dilateLaurentThree W0))
    (hWformal : W = residueLaurentTransport r (dilateLaurentThree W0))
    (q_c : E) (X : Set E)
    (hX : ∀ x : E, x ∈ lattice E (j : ℤ) → x ∈ X)
    (hcertificate : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x))
    (hqc_mem : q_c ∈
      lattice E ((1 - (w : ℤ)) - (((d + 1 : ℕ) : ℤ)))) :
    (psiE.character (-(q_c ^ 2 /
      ((2 : E) * ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
        algebraMap F E c)))) : ℂ) =
      (correctionValue
        (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
        (actualNegativeCorrectionCoefficient (m : ℤ) a W D)
        (phase (m : ℤ) a C) : ℂ) := by
  let c0 : (ResidueField F)⸨X⸩ :=
    shiftedFiniteJet (-(d : ℤ)) R (fun i => p.coeff i.val)
  obtain ⟨hc0ord, hcrem, hc0transport⟩ :=
    shared_coefficient_model_of_actual_order
      F r d j R hjd hR rhoF hrhoF c hc p hbase
  have hCtransport : C ^ 3 =
      residueLaurentTransport r (dilateLaurentThree c0) := by
    rw [hc0transport]
    simpa only [hr] using hC
  have hcube : ∀ z : ResidueField E,
      absoluteTraceAddCharThree (ResidueField E) psi0 (z ^ 3) =
        absoluteTraceAddCharThree (ResidueField E) psi0 z := by
    intro z
    exact absoluteTraceAddCharThree_cube (ResidueField E) psi0 z
  have hjdClass : (j : ℤ) ≤ (d : ℤ) + 1 := by omega
  have hclass := selected_qc_class_of_trace_and_actual_model_evaluation
    F E hdeg hres (inferInstance : CharP (ResidueField E) 3)
    e he h3F h3E w d j R hjd hprec hR
    PsiF hPsiF (absoluteTraceAddCharThree (ResidueField E) psi0) hPsiE
    psiF hcondF psiE hcondE htrace rhoF hrhoF pi hpi hnormrho
    c c0 W0 D Q C A hc0ord hcrem hQord hDcoord hW
    r hr hcompat hcube hDQ hCtransport hA q_c X hX hcertificate hqc_mem hjdClass
  have hQ_mem : selectedQFieldAtRadius E w d j R pi Q ∈
      lattice E ((1 - (w : ℤ)) - (((d + 1 : ℕ) : ℤ))) := by
    have hmem := selectedQFieldAtRadius_mem_lattice E w d j R hR pi hpi Q
    have hdepth : ((1 - (w : ℤ)) - (((d + 1 : ℕ) : ℤ))) =
        -((w + d : ℕ) : ℤ) := by omega
    rw [hdepth]
    exact hmem
  have hclass' :
      latticeQuotientMk E (sub_le_sub_left hjdClass (1 - (w : ℤ)))
          ⟨q_c, hqc_mem⟩ =
        latticeQuotientMk E (sub_le_sub_left hjdClass (1 - (w : ℤ)))
          ⟨selectedQFieldAtRadius E w d j R pi Q, hQ_mem⟩ := by
    simpa using hclass
  have hm : ¬ (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hprime
  have hAW : A ^ 3 = W := hA.trans hWformal.symm
  have hselectedPhase := quadratic_phase_at_actual_denominator
    F E hram hres e he h3E w m d j R hprime hprec hR hjPhase hRw hgap
    psi0 hPsiE psiE hcondE pi hpi rhoF hrhoF hclose a ha c hc p hbase
    C Q A D hC hDne hDcoord hDQ (by rw [hQord])
  have hcorrection := stationaryCorrection_residue_bridge_absoluteTrace
    psi0 (m : ℤ) hm a ha A W C D hDne hAW
  have hselected := hselectedPhase.trans
    (congrArg (fun z : ℂˣ => (z : ℂ)) hcorrection.symm)
  obtain ⟨hxnu, h2⟩ := actual_beta_add_base_and_two_orders
    F E m d hprime hram pi hpi a ha c hc
  exact normalized_cubic_stationary_phase_eq_correctionValue_of_certificates
    E psiE (w : ℤ) (d : ℤ) (S m d : ℤ) (j : ℤ)
    hcondE hjdClass q_c (selectedQFieldAtRadius E w d j R pi Q)
    ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) + algebraMap F E c)
    hqc_mem hQ_mem hclass' hxnu h2 (by omega) psi0 (m : ℤ) a W D C hselected

end GL3LLC.StationaryActualNormalizedCubic
