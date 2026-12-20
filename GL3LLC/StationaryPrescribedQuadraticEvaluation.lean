import GL3LLC.StationaryPrescribedDenominatorTransport
import GL3LLC.StationaryQuadraticCoordinateWitness

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries
open HahnSeries

namespace GL3LLC.StationaryPrescribedQuadraticEvaluation

open GL3LLC.StationaryPrescribedDenominatorTransport
open GL3LLC.StationaryQuadraticCoordinateBridge
open GL3LLC.StationaryQuadraticCoordinateWitness
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.TruncatedCorrection
open GL3LLC.ResidualCharThree
open GL3LLC.LaurentSupport
open GL3LLC.CorrectionCharacter

/-! Evaluate the selected quadratic phase at a prescribed denominator.  The
only coordinate hypothesis concerns its integral linear denominator; the
quadratic-phase coordinate is supplied by the constructed witness and
transported by denominator stability. -/

set_option maxHeartbeats 4000000 in
theorem selectedQFieldAtRadius_quadratic_phase_evaluation_of_prescribed_denominator_coordinate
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
          GL3LLC.FormalResidue.phase m a C))).order)
    (x : E) (z : ringOfIntegers E)
    (hz : (z : E) = x * ((2 : E) * (pi : E) ^ S))
    (hcoord : truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
        (by omega) (by omega) pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1)) z) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) (R + 1))
        (PowerSeries.C (2 : ResidueField E) *
          scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase m a C)))
    (h2 : ord E (2 : E) = (0 : WithTop ℤ))
    (hx : ord E x = ((-(S : ℤ)) : WithTop ℤ))
    (hgap : w + 2 * d ≤ R + S) :
    (psiE.character
        (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
          ((2 : E) * x))) : ℂ) =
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
  have hq : selectedQFieldAtRadius E w d j R pi Q ∈
      lattice E (-((w : ℤ) + d)) := by
    simpa only [Nat.cast_add] using
      selectedQFieldAtRadius_mem_lattice E w d j R hR pi hpi Q
  have htransport := negative_quadratic_phase_eq_concrete
    E e he h3 R S hprec pi hpi den hden x z hz hcoord h2
    psiE w d hcond (selectedQFieldAtRadius E w d j R pi Q) hq hx hgap
  rw [htransport]
  exact selectedQFieldAtRadius_quadratic_phase_evaluation_of_constructed_coordinate
    E e he h3 w d j R S s hprec hR hs hj psi0 hPsi psiE hcond pi hpi
    m hm a ha C Q A D hD hDcoord hDQ hphaseord hQord hYord

end GL3LLC.StationaryPrescribedQuadraticEvaluation
