import GL3LLC.StationaryQuadraticCoordinateBridge
import GL3LLC.StationaryQuadraticEvaluationCompletion

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries BigOperators
open HahnSeries

namespace GL3LLC.StationaryQuadraticCoordinateWitness

open GL3LLC.StationaryQuadraticCoordinateBridge
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.TruncatedCorrection
open GL3LLC.ResidualCharThree
open GL3LLC.LaurentSupport
open GL3LLC.StationaryQuadraticEvaluationCompletion
open GL3LLC.CorrectionCharacter

/-!
This is the concrete witness layer for the quadratic stationary evaluation.
`selectedQFieldAtRadius_quadratic_phase_evaluation` deliberately exposes the
field element, its integral numerator, and the truncated-coordinate equality
as hypotheses.  The coordinate construction proves that these data can be
chosen canonically from the formal phase denominator.  The order hypotheses
below are the exact finite-depth conditions used by that construction; no
field/formal character equality is assumed here.
-/

set_option maxHeartbeats 3000000 in
theorem exists_selected_quadratic_phase_coordinate_witness
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [CharP (ResidueField E) 3]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w d j R S s : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hR : d - j ≤ R)
    (hs : s + 2 * (w + d) = w + R + S)
    (hj : j + w + d ≤ S)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : ResidueField E) (ha : a ≠ 0)
    (C Q : (ResidueField E)⸨X⸩)
    (hphaseord : (GL3LLC.FormalResidue.phase m a C).order =
      -((S : ℕ) : ℤ))
    (hQord : -((w + d : ℕ) : ℤ) ≤ Q.order)
    (hYord : -((w + R : ℕ) : ℤ) ≤
      (-(Q ^ 2 /
        ((2 : (ResidueField E)⸨X⸩) *
          GL3LLC.FormalResidue.phase m a C))).order) :
    let den : PowerSeries (ResidueField E) :=
      PowerSeries.C (2 : ResidueField E) *
        scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase m a C)
    let hden : IsUnit den :=
      two_mul_scaledLaurentPowerSeries_isUnit_of_order_eq S
        (GL3LLC.FormalResidue.phase m a C)
        (GL3LLC.FormalResidue.phase_ne_zero m hm a ha C) hphaseord
    ∃ xnu : E, ∃ zPhase : ringOfIntegers E,
      ((zPhase : E) =
        (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
            ((2 : E) * xnu))) * (pi : E) ^ (w + R)) ∧
      truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
          (by omega) (by omega) pi hpi
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1))
            zPhase) =
        Ideal.Quotient.mk
          (truncationIdeal (ResidueField E) (R + 1))
          (scaledLaurentPowerSeries (w + R)
            (-(Q ^ 2 /
              ((2 : (ResidueField E)⸨X⸩) *
                GL3LLC.FormalResidue.phase m a C)))) := by
  dsimp only
  let den : PowerSeries (ResidueField E) :=
    PowerSeries.C (2 : ResidueField E) *
      scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase m a C)
  let hden : IsUnit den :=
    two_mul_scaledLaurentPowerSeries_isUnit_of_order_eq S
      (GL3LLC.FormalResidue.phase m a C)
      (GL3LLC.FormalResidue.phase_ne_zero m hm a ha C) hphaseord
  refine ⟨concreteStationaryXnu E e he h3 R S hprec pi hpi den hden,
    selectedQuadraticPhaseIntegral E e he h3 w d j R S s hprec
      pi hpi Q den hden, ?_, ?_⟩
  · exact selectedQuadraticPhaseIntegral_field_identity
      E e he h3 w d j R S s hprec hs pi hpi Q den hden
  · exact selectedQFieldAtRadius_quadratic_phase_coordinate
      E e he h3 w d j R S s hprec hR hs hj pi hpi m hm a ha C Q
      hphaseord hQord hYord

/-! The witness is now consumed by the field/formal evaluation theorem.  This
wrapper removes only the coordinate-selection fields from that theorem; the
normalization identity `hDQ`, the canonical extension-jet identification, and
the phase-order hypotheses remain explicit manuscript data. -/

set_option maxHeartbeats 4000000 in
theorem selectedQFieldAtRadius_quadratic_phase_evaluation_of_constructed_coordinate
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [CharP (ResidueField E) 3]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w d j R S s : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hR : d - j ≤ R)
    (hs : s + 2 * (w + d) = w + R + S)
    (hj : j + w + d ≤ S)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsi : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiE : LocalAddCharData E)
    (hcond : psiE.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : ResidueField E) (ha : a ≠ 0)
    (C Q A D : (ResidueField E)⸨X⸩)
    (hD : D ≠ 0)
    (hDcoord : D = shiftedFiniteJet (w : ℤ) R
      (canonicalExtensionJet E e he h3 w R hprec
        (absoluteTraceAddCharThree (ResidueField E) psi0) hPsi
        psiE hcond pi hpi))
    (hDQ : D * Q = C * A)
    (hphaseord : (GL3LLC.FormalResidue.phase m a C).order =
      -((S : ℕ) : ℤ))
    (hQord : -((w + d : ℕ) : ℤ) ≤ Q.order)
    (hYord : -((w + R : ℕ) : ℤ) ≤
      (-(Q ^ 2 /
        ((2 : (ResidueField E)⸨X⸩) *
          GL3LLC.FormalResidue.phase m a C))).order) :
    (psiE.character
        (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
          ((2 : E) *
            (concreteStationaryXnu E e he h3 R S hprec pi hpi
              (PowerSeries.C (2 : ResidueField E) *
                scaledLaurentPowerSeries S
                  (GL3LLC.FormalResidue.phase m a C))
              (two_mul_scaledLaurentPowerSeries_isUnit_of_order_eq S
                (GL3LLC.FormalResidue.phase m a C)
                (GL3LLC.FormalResidue.phase_ne_zero m hm a ha C)
                hphaseord))))) : ℂ) =
      (absoluteTraceAddCharThreeUnits (ResidueField E) psi0
        (-logResidue
          (C ^ 2 * A ^ 2 /
            ((2 : (ResidueField E)⸨X⸩) *
              GL3LLC.FormalResidue.phase m a C * D))) : ℂ) := by
  let den : PowerSeries (ResidueField E) :=
    PowerSeries.C (2 : ResidueField E) *
      scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase m a C)
  let hden : IsUnit den :=
    two_mul_scaledLaurentPowerSeries_isUnit_of_order_eq S
      (GL3LLC.FormalResidue.phase m a C)
      (GL3LLC.FormalResidue.phase_ne_zero m hm a ha C) hphaseord
  let xnu := concreteStationaryXnu E e he h3 R S hprec pi hpi den hden
  let zPhase := selectedQuadraticPhaseIntegral E e he h3 w d j R S s hprec
    pi hpi Q den hden
  have hzPhase :
      (zPhase : E) =
        (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
            ((2 : E) * xnu))) * (pi : E) ^ (w + R) := by
    dsimp [zPhase, xnu]
    exact selectedQuadraticPhaseIntegral_field_identity
      E e he h3 w d j R S s hprec hs pi hpi Q den hden
  have hcoord :
      truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
          (by omega) (by omega) pi hpi
          (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1))
            zPhase) =
        Ideal.Quotient.mk
          (truncationIdeal (ResidueField E) (R + 1))
          (scaledLaurentPowerSeries (w + R)
            (-(Q ^ 2 /
              ((2 : (ResidueField E)⸨X⸩) *
                GL3LLC.FormalResidue.phase m a C)))) := by
    dsimp [zPhase, den, hden]
    exact selectedQFieldAtRadius_quadratic_phase_coordinate
      E e he h3 w d j R S s hprec hR hs hj pi hpi m hm a ha C Q
      hphaseord hQord hYord
  simpa [den, hden, xnu] using
    (selectedQFieldAtRadius_quadratic_phase_evaluation
      E e he h3 w d j R hprec psi0 hPsi psiE hcond pi hpi m hm a ha
      D Q C A hD hDcoord hDQ xnu zPhase hzPhase hcoord)

end GL3LLC.StationaryQuadraticCoordinateWitness
