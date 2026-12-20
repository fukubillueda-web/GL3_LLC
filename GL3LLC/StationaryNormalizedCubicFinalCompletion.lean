import GL3LLC.StationarySelectedClassCompletion
import GL3LLC.StationaryQuadraticEvaluationCompletion
import GL3LLC.StationaryQuadraticPhaseBridge

open LanglandsFirstMainLemma
open scoped LaurentSeries

namespace GL3LLC.StationaryNormalizedCubicFinalCompletion

open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.ResidualCharThree

/--
Final stationary phase composition, in certificate form.

The two substantive certificates are already proved elsewhere:
* `selected_qc_class_of_trace_and_actual_model_evaluation` produces `hclass`
  from the trace certificate and the selected-Q model calculation;
* `selectedQFieldAtRadius_quadratic_phase_eq_correctionValue` produces
  `hselected` from the concrete truncated-DVR coordinate calculation.

Thus this theorem contains no `hQeval`, no equality `q_c = Q`, and no
field/formal equality assumption.  It is the final representative-independence
composition needed in the normalized cubic stationary argument.
-/
theorem normalized_cubic_stationary_phase_eq_correctionValue_of_certificates
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    (psiE : LocalAddCharData E)
    (w d S j : Int)
    (hcond : psiE.conductor = w - 1)
    (hjd : j ≤ d + 1)
    (q_c qQ xnu : E)
    (hqc_mem : q_c ∈ lattice E ((1 - w) - (d + 1)))
    (hQ_mem : qQ ∈ lattice E ((1 - w) - (d + 1)))
    (hclass :
      latticeQuotientMk E (sub_le_sub_left hjd (1 - w)) ⟨q_c, hqc_mem⟩ =
        latticeQuotientMk E (sub_le_sub_left hjd (1 - w)) ⟨qQ, hQ_mem⟩)
    (hxnu : ord E xnu = ((-S : Int) : WithTop Int))
    (h2 : ord E (2 : E) = (0 : WithTop Int))
    (hjPhase : j ≤ S - w - d)
    (psi0 : FiniteAddChar (ZMod 3))
    (m : Int) (a : ResidueField E)
    (W D C : (ResidueField E)⸨X⸩)
    (hselected :
      (psiE.character (-(qQ ^ 2 / ((2 : E) * xnu))) : Complex) =
        (correctionValue
          (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
          (actualNegativeCorrectionCoefficient m a W D)
          (phase m a C) : Complex)) :
    (psiE.character (-(q_c ^ 2 / ((2 : E) * xnu))) : Complex) =
      (correctionValue
        (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
        (actualNegativeCorrectionCoefficient m a W D)
        (phase m a C) : Complex) := by
  have hrepresentative :=
    GL3LLC.StationaryQuadraticPhaseBridge.quotient_class_eq_implies_negative_quadratic_phase
        (E := E) (psiE := psiE)
        (w := w) (d := d) (S := S) (j := j)
        (hcond := hcond) (hjd := hjd)
        (q := q_c) (Q := qQ) (xnu := xnu)
        (hq := hqc_mem) (hQ := hQ_mem)
        (hclass := hclass)
        (hxnu := hxnu) (h2 := h2) (hj := hjPhase)
  exact
    (congrArg (fun u : Complexˣ => (u : Complex)) hrepresentative).symm.trans
      hselected

end GL3LLC.StationaryNormalizedCubicFinalCompletion


namespace GL3LLC.StationaryNormalizedCubicFinalCompletion

open GL3LLC.CorrectionCharacter
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.ResidualCharThree
open GL3LLC.TruncatedCorrection

set_option maxHeartbeats 3000000

/--
End-to-end normalized cubic stationary phase identity.

This constructs both intermediate certificates from the primitive trace,
finite-coordinate, and normalized-cubic data. It has no hQeval premise,
no equality q_c = Q, and no field/formal character-equality premise.
-/
theorem normalized_cubic_stationary_phase_eq_correctionValue
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [IsTopologicalRing F] [IsModuleTopology F E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (e : Int) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop Int))
    (h3E : ord E (3 : E) = ((3 * e : Int) : WithTop Int))
    (w d j R : Nat) (hjd : j ≤ d)
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (hR : d - j ≤ R)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsiE : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E)
    (hcondE : psiE.conductor = (w : Int) - 1)
    (htrace : psiE.character = psiF.character.compTrace)
    (rhoF : ringOfIntegers F)
    (hrhoF : (ValuativeRel.valuation F).IsUniformizer (rhoF : F))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hnormrho : (rhoF : F) = Algebra.norm F (pi : E))
    (c : F) (c0 W0 : (ResidueField F)⸨X⸩)
    (D Q C A W : (ResidueField E)⸨X⸩)
    (hc0ord : c0.order = -((d : Nat) : Int))
    (hcrem : c -
        GL3LLC.StationaryFieldFormalEvaluation.selectedCFieldAtRadius
          F d j R rhoF c0 ∈ lattice F (1 - (j : Int)))
    (hQord : Q.order = -((w + d : Nat) : Int))
    (hDcoord :
      D = GL3LLC.CorrectionCharacter.shiftedFiniteJet (w : Int) R
        (GL3LLC.StationaryFieldFormalEvaluation.canonicalExtensionJet
          E e he h3E w R hprec
          (absoluteTraceAddCharThree (ResidueField E) psi0) hPsiE
          psiE hcondE pi hpi))
    (hW :
      W0 = GL3LLC.CorrectionCharacter.finiteJet R
        (GL3LLC.StationaryFieldFormalEvaluation.canonicalBaseJetAtRadius
          F e he h3F R hprec PsiF hPsiF psiF hcondF rhoF hrhoF))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F,
      absoluteTraceAddCharThree (ResidueField E) psi0 (r z) = PsiF z)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport r
        (GL3LLC.StationaryFieldFormalEvaluation.dilateLaurentThree c0))
    (hA : A ^ 3 =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport r
        (GL3LLC.StationaryFieldFormalEvaluation.dilateLaurentThree W0))
    (hWformal : W =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport r
        (GL3LLC.StationaryFieldFormalEvaluation.dilateLaurentThree W0))
    (q_c : E) (X : Set E)
    (hX : ∀ x : E, x ∈ lattice E (j : Int) → x ∈ X)
    (hcertificate : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x))
    (hqc_mem : q_c ∈
      lattice E ((1 - (w : Int)) - (((d + 1 : Nat) : Int))))
    (hjdClass : (j : Int) ≤ (d : Int) + 1)
    (m : Int) (hm : ¬ (3 : Int) ∣ m)
    (a : ResidueField E) (ha : a ≠ 0)
    (hDne : D ≠ 0)
    (xnu : E)
    (S : Int)
    (hxnu : ord E xnu = ((-S : Int) : WithTop Int))
    (h2 : ord E (2 : E) = (0 : WithTop Int))
    (hjPhase : (j : Int) ≤ S - (w : Int) - (d : Int))
    (zPhase : ringOfIntegers E)
    (hzPhase :
      (zPhase : E) =
        (-(GL3LLC.StationaryFieldFormalEvaluation.selectedQFieldAtRadius
              E w d j R pi Q ^ 2 / ((2 : E) * xnu))) *
          (pi : E) ^ (w + R))
    (hcoord :
      GL3LLC.StationaryQuadraticEvaluationCompletion.truncatedDVRMap
          E e he h3E R hprec pi hpi
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1))
            zPhase) =
        Ideal.Quotient.mk
          (GL3LLC.TruncatedCorrection.truncationIdeal
            (ResidueField E) (R + 1))
          (GL3LLC.StationaryFieldFormalEvaluation.scaledLaurentPowerSeries (w + R)
            (-(Q ^ 2 /
              ((2 : (ResidueField E)⸨X⸩) *
                GL3LLC.FormalResidue.phase m a C))))) :
    (psiE.character (-(q_c ^ 2 / ((2 : E) * xnu))) : Complex) =
      (GL3LLC.CorrectionCharacter.correctionValue
        (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
        (GL3LLC.CorrectionCharacter.actualNegativeCorrectionCoefficient
          m a W D)
        (GL3LLC.FormalResidue.phase m a C) : Complex) := by
  have hcube : ∀ z : ResidueField E,
      absoluteTraceAddCharThree (ResidueField E) psi0 (z ^ 3) =
        absoluteTraceAddCharThree (ResidueField E) psi0 z := by
    intro z
    exact absoluteTraceAddCharThree_cube (ResidueField E) psi0 z
  have hclass :=
    GL3LLC.StationaryFieldFormalEvaluation.selected_qc_class_of_trace_and_actual_model_evaluation
      F E hdeg hres (inferInstance : CharP (ResidueField E) 3)
      e he h3F h3E w d j R hjd hprec hR
      PsiF hPsiF (absoluteTraceAddCharThree (ResidueField E) psi0) hPsiE
      psiF hcondF psiE hcondE htrace rhoF hrhoF pi hpi hnormrho
      c c0 W0 D Q C A hc0ord hcrem hQord hDcoord hW
      r hr hcompat hcube hDQ hC hA q_c X hX hcertificate hqc_mem hjdClass
  have hQ_mem :
      GL3LLC.StationaryFieldFormalEvaluation.selectedQFieldAtRadius
          E w d j R pi Q ∈
        lattice E ((1 - (w : Int)) - (((d + 1 : Nat) : Int))) := by
    have hmem :=
      GL3LLC.StationaryFieldFormalEvaluation.selectedQFieldAtRadius_mem_lattice
        E w d j R hR pi hpi Q
    have hdepth :
        ((1 - (w : Int)) - (((d + 1 : Nat) : Int))) =
          -((w + d : Nat) : Int) := by
      push_cast
      omega
    rw [hdepth]
    exact hmem
  have hclass' :
      latticeQuotientMk E (sub_le_sub_left hjdClass (1 - (w : Int)))
          ⟨q_c, hqc_mem⟩ =
        latticeQuotientMk E (sub_le_sub_left hjdClass (1 - (w : Int)))
          ⟨GL3LLC.StationaryFieldFormalEvaluation.selectedQFieldAtRadius
              E w d j R pi Q, hQ_mem⟩ := by
    simpa using hclass
  have hAW : A ^ 3 = W := hA.trans hWformal.symm
  have hselected :=
    GL3LLC.StationaryQuadraticEvaluationCompletion.selectedQFieldAtRadius_quadratic_phase_eq_correctionValue
      E e he h3E w d j R hprec psi0 hPsiE psiE hcondE pi hpi
      m hm a ha D Q C A W hDne hDcoord hDQ hAW
      xnu zPhase hzPhase hcoord
  exact normalized_cubic_stationary_phase_eq_correctionValue_of_certificates
    E psiE (w : Int) (d : Int) S (j : Int)
    hcondE hjdClass q_c
    (GL3LLC.StationaryFieldFormalEvaluation.selectedQFieldAtRadius
      E w d j R pi Q)
    xnu hqc_mem hQ_mem hclass'
    hxnu h2 hjPhase psi0 m a W D C hselected

end GL3LLC.StationaryNormalizedCubicFinalCompletion
