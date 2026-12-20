import GL3LLC.StationaryActualModelEvaluation
import Mathlib.Tactic

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries BigOperators
open HahnSeries

namespace GL3LLC.StationaryFieldFormalEvaluation

open GL3LLC.CorrectionCharacter
open GL3LLC.LocalCorrectionCharacter

set_option maxHeartbeats 3000000

/-!  Additivity of the norm phase need not be separately supplied in this
comparison. The selected coefficient and the trace-character representative
define two additive
characters of `E`.  Their values agree on the stationary Teichmuller
monomials, and hence on the whole stationary lattice. -/

theorem selected_Q_qc_phase_agreement_of_trace_certificate
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [IsTopologicalRing F] [IsModuleTopology F E]
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : Int) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop Int))
    (h3E : ord E (3 : E) = ((3 * e : Int) : WithTop Int))
    (w d j R : Nat) (hjd : j ≤ d)
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (hR : d - j ≤ R)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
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
    (D Q C A : (ResidueField E)⸨X⸩)
    (hc0ord : c0.order = -((d : Nat) : Int))
    (hcrem : c - selectedCFieldAtRadius F d j R rhoF c0 ∈
      lattice F (1 - (j : Int)))
    (hQord : Q.order = -((w + d : Nat) : Int))
    (hD :
      D = shiftedFiniteJet (w : Int) R
        (canonicalExtensionJet E e he h3E w R hprec
          PsiE hPsiE psiE hcondE pi hpi))
    (hW :
      W0 = finiteJet R
        (canonicalBaseJetAtRadius F e he h3F R hprec
          PsiF hPsiF psiF hcondF rhoF hrhoF))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F, PsiE (r z) = PsiF z)
    (hcube : ∀ z : ResidueField E, PsiE (z ^ 3) = PsiE z)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport r
        (dilateLaurentThree c0))
    (hA : A ^ 3 =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport r
        (dilateLaurentThree W0))
    (q_c : E) (X : Set E)
    (hX : ∀ x : E, x ∈ lattice E (j : Int) → x ∈ X)
    (hcertificate : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x))
    (hqc_mem : q_c ∈
      lattice E ((1 - (w : Int)) - (((d + 1 : Nat) : Int)))) :
    ∀ x : E, x ∈ lattice E (j : Int) →
      (psiE.character
          (selectedQFieldAtRadius E w d j R pi Q * x) : Complex) =
        (psiE.character (q_c * x) : Complex) := by
  let qQ : E := selectedQFieldAtRadius E w d j R pi Q
  have hqQ_mem : qQ ∈ lattice E (-((w + d : Nat) : Int)) := by
    exact selectedQFieldAtRadius_mem_lattice E w d j R hR pi hpi Q
  have hqc_eval :=
    StationaryFieldFormalBridge.qc_character_evaluation_of_trace_certificate
      F E psiF psiE htrace q_c c X hcertificate
  have hphase :=
    phase_agreement_on_stationary_lattice_of_monomials
      E (3 * e) (by omega) h3E j d hjd (by
        push_cast
        omega) pi hpi
      (fun x : E => (psiE.character (qQ * x) : Complex))
      (fun x : E => (psiE.character (q_c * x) : Complex))
      (by simp)
      (by simp)
      (by
        intro x y _ _
        have hadd :=
          ContinuousAddChar.map_add_eq_mul psiE.character (qQ * x) (qQ * y)
        simpa [mul_add] using
          congrArg (fun u : Complexˣ => (u : Complex)) hadd)
      (by
        intro x y _ _
        have hadd :=
          ContinuousAddChar.map_add_eq_mul psiE.character (q_c * x) (q_c * y)
        simpa [mul_add] using
          congrArg (fun u : Complexˣ => (u : Complex)) hadd)
      (by
        intro z hz
        have hprod := mul_mem_lattice E hqQ_mem hz
        have hdepth :
            -((w + d : Nat) : Int) + (((d + 1 : Nat) : Int)) =
              1 - (w : Int) := by
          push_cast
          omega
        rw [hdepth] at hprod
        have htriv := psiE.isConductor.trivial (qQ * z) (by
          simpa [hcondE] using hprod)
        exact congrArg (fun u : Complexˣ => (u : Complex)) htriv)
      (by
        intro z hz
        have hprod := mul_mem_lattice E hqc_mem hz
        have hdepth :
            ((1 - (w : Int)) - (((d + 1 : Nat) : Int))) +
                (((d + 1 : Nat) : Int)) =
              1 - (w : Int) := by omega
        rw [hdepth] at hprod
        have htriv := psiE.isConductor.trivial (q_c * z) (by
          simpa [hcondE] using hprod)
        exact congrArg (fun u : Complexˣ => (u : Complex)) htriv)
      (by
        intro i hi z
        let zF : ResidueField F := r.symm z
        let monomial : E :=
          (teichmuller E z : E) * (pi : E) ^ (j + i)
        have hil : j ≤ j + i := Nat.le_add_right j i
        have hid : j + i ≤ d := by omega
        have hactual :=
          selected_Q_actual_C_monomial_agreement
            F E hdeg hres hcharE e he h3F h3E w d j R (j + i)
            hprec hil hid hR PsiF hPsiF PsiE hPsiE psiF hcondF
            psiE hcondE rhoF hrhoF pi hpi hnormrho c c0 W0 D Q C A
            hc0ord hcrem hQord hD hW r hr hcompat hcube hDQ hC hA zF
        have hteich : (teichmuller E z : E) ∈ lattice E 0 :=
          (mem_lattice_zero_iff E).2 (teichmuller E z).property
        have hpipow :
            (pi : E) ^ (j + i) ∈
              lattice E (((j + i : Nat) : Int)) := by
          rw [mem_lattice, ord_pow, ord_uniformizer E hpi]
          simp
        have hmonomial : monomial ∈ lattice E (j : Int) := by
          have hmul := mul_mem_lattice E hteich hpipow
          have hjle : (j : Int) ≤ ((j + i : Nat) : Int) := by
            exact_mod_cast hil
          apply lattice_antitone E hjle
          simpa [monomial] using hmul
        have hqc := hqc_eval monomial (hX monomial hmonomial)
        have hqcC :=
          congrArg (fun u : Complexˣ => (u : Complex)) hqc
        have hrz : r zF = z := by simp [zF]
        rw [hrz] at hactual
        exact hactual.trans hqcC.symm)
  simpa [qQ] using hphase

/- The direct finite-duality conclusion.  Unlike
`selected_qc_class_of_trace_and_model_evaluation`, this theorem has no
`hQeval` premise: the needed linear-character equality is obtained above
from the monomial comparison and the trace certificate. -/
theorem selected_qc_class_of_trace_and_actual_model_evaluation
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [IsTopologicalRing F] [IsModuleTopology F E]
    (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : Int) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop Int))
    (h3E : ord E (3 : E) = ((3 * e : Int) : WithTop Int))
    (w d j R : Nat) (hjd : j ≤ d)
    (hprec : (((R + 1 : Nat) : Int)) ≤ e)
    (hR : d - j ≤ R)
    (PsiF : FiniteAddChar (ResidueField F)) (hPsiF : PsiF ≠ 1)
    (PsiE : FiniteAddChar (ResidueField E)) (hPsiE : PsiE ≠ 1)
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
    (D Q C A : (ResidueField E)⸨X⸩)
    (hc0ord : c0.order = -((d : Nat) : Int))
    (hcrem : c - selectedCFieldAtRadius F d j R rhoF c0 ∈
      lattice F (1 - (j : Int)))
    (hQord : Q.order = -((w + d : Nat) : Int))
    (hD :
      D = shiftedFiniteJet (w : Int) R
        (canonicalExtensionJet E e he h3E w R hprec
          PsiE hPsiE psiE hcondE pi hpi))
    (hW :
      W0 = finiteJet R
        (canonicalBaseJetAtRadius F e he h3F R hprec
          PsiF hPsiF psiF hcondF rhoF hrhoF))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (hcompat : ∀ z : ResidueField F, PsiE (r z) = PsiF z)
    (hcube : ∀ z : ResidueField E, PsiE (z ^ 3) = PsiE z)
    (hDQ : D * Q = C * A)
    (hC : C ^ 3 =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport r
        (dilateLaurentThree c0))
    (hA : A ^ 3 =
      GL3LLC.StrictKappaTransportCompatibility.residueLaurentTransport r
        (dilateLaurentThree W0))
    (q_c : E) (X : Set E)
    (hX : ∀ x : E, x ∈ lattice E (j : Int) → x ∈ X)
    (hcertificate : ∀ x ∈ X,
      psiF.character (Algebra.trace F E (q_c * x)) =
        psiF.character (c * Algebra.norm F x))
    (hqc_mem : q_c ∈
      lattice E ((1 - (w : Int)) - (((d + 1 : Nat) : Int))))
    (hjdClass : (j : Int) ≤ (d : Int) + 1) :
    latticeQuotientMk E (sub_le_sub_left hjdClass (1 - (w : Int)))
        ⟨q_c, hqc_mem⟩ =
      latticeQuotientMk E (sub_le_sub_left hjdClass (1 - (w : Int)))
        ⟨selectedQFieldAtRadius E w d j R pi Q, by
          have hmem :=
            selectedQFieldAtRadius_mem_lattice E w d j R hR pi hpi Q
          have hdepth :
              ((1 - (w : Int)) - ((d : Int) + 1)) =
                -((w + d : Nat) : Int) := by
            push_cast
            omega
          rw [hdepth]
          exact hmem⟩ := by
  have hphase :=
    selected_Q_qc_phase_agreement_of_trace_certificate
      F E hdeg hres hcharE e he h3F h3E w d j R hjd hprec hR
      PsiF hPsiF PsiE hPsiE psiF hcondF psiE hcondE htrace
      rhoF hrhoF pi hpi hnormrho c c0 W0 D Q C A hc0ord hcrem
      hQord hD hW r hr hcompat hcube hDQ hC hA q_c X hX hcertificate
      hqc_mem
  apply GL3LLC.StrictStationaryLaurentCoordinates.qc_to_Q_finite_duality_class
    E psiE (w : Int) (d : Int) (j : Int) hcondE hjdClass q_c
      (selectedQFieldAtRadius E w d j R pi Q)
  · intro x hx
    apply Units.ext
    exact (hphase x hx).symm

end GL3LLC.StationaryFieldFormalEvaluation
