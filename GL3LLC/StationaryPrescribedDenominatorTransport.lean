import GL3LLC.StationaryQuadraticCoordinateBridge
import GL3LLC.StationaryDenominatorStability

open LanglandsFirstMainLemma
open scoped PowerSeries

namespace GL3LLC.StationaryPrescribedDenominatorTransport

open GL3LLC.StationaryQuadraticCoordinateBridge
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.TruncatedCorrection
open GL3LLC.StationaryDenominatorStability

/-! Transport the constructed stationary denominator to any prescribed field
element with the same integral denominator coordinate.  The coordinate input
is at the denominator level; no quadratic-phase coordinate is assumed. -/

theorem ord_ringUnit_eq_zero
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (u : (ringOfIntegers E)ˣ) :
    ord E ((u : ringOfIntegers E) : E) = 0 := by
  let v : unitGroup E := (unitGroupMulEquivRingOfIntegers E).symm u
  exact (mem_unitGroup_iff_ord_eq_zero E (v : Eˣ)).1 v.property

theorem concreteStationaryXnu_ord
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R S : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (den : PowerSeries (ResidueField E)) (hden : IsUnit den)
    (h2 : ord E (2 : E) = (0 : WithTop ℤ)) :
    ord E (concreteStationaryXnu E e he h3 R S hprec pi hpi den hden) =
      ((-(S : ℤ)) : WithTop ℤ) := by
  rw [concreteStationaryXnu, ord_div, ord_ringUnit_eq_zero,
    ord_mul, h2, ord_pow, ord_uniformizer E hpi]
  simp

theorem prescribed_denominator_congruent_concrete
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R S : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (den : PowerSeries (ResidueField E)) (hden : IsUnit den)
    (x : E) (z : ringOfIntegers E)
    (hz : (z : E) = x * ((2 : E) * (pi : E) ^ S))
    (hcoord : truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
        (by omega) (by omega) pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1)) z) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) (R + 1)) den)
    (h2 : ord E (2 : E) = (0 : WithTop ℤ)) :
    x - concreteStationaryXnu E e he h3 R S hprec pi hpi den hden ∈
      lattice E ((R : ℤ) + 1 - S) := by
  let u : (ringOfIntegers E)ˣ :=
    phaseDenominatorRingUnit E e he h3 R hprec pi hpi den hden
  let I := IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1)
  let T := truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
    (by omega) (by omega) pi hpi
  have hquot : Ideal.Quotient.mk I z =
      Ideal.Quotient.mk I (u : ringOfIntegers E) := by
    apply T.injective
    exact hcoord.trans
      (phaseDenominatorRingUnit_coordinate E e he h3 R hprec
        pi hpi den hden).symm
  have hdiff : z - (u : ringOfIntegers E) ∈ I :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hquot
  have hnum : (z : E) - ((u : ringOfIntegers E) : E) ∈
      lattice E ((R + 1 : ℕ) : ℤ) :=
    (mem_maximalIdeal_pow_iff_mem_lattice E (R + 1)
      (z - (u : ringOfIntegers E))).1 hdiff
  have hinv : ((2 : E) * (pi : E) ^ S)⁻¹ ∈
      lattice E (-(S : ℤ)) := by
    rw [mem_lattice, ord_inv, ord_mul, h2, ord_pow,
      ord_uniformizer E hpi]
    simp
  have hscaled := mul_mem_lattice E hnum hinv
  have hid : ((z : E) - ((u : ringOfIntegers E) : E)) *
        ((2 : E) * (pi : E) ^ S)⁻¹ =
      x - concreteStationaryXnu E e he h3 R S hprec pi hpi den hden := by
    rw [hz]
    dsimp [concreteStationaryXnu, u]
    field_simp [hpi.ne_zero]
  rw [hid] at hscaled
  simpa [Nat.cast_add, Nat.cast_one, sub_eq_add_neg] using hscaled

theorem negative_quadratic_phase_eq_concrete
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R S : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (den : PowerSeries (ResidueField E)) (hden : IsUnit den)
    (x : E) (z : ringOfIntegers E)
    (hz : (z : E) = x * ((2 : E) * (pi : E) ^ S))
    (hcoord : truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
        (by omega) (by omega) pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1)) z) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) (R + 1)) den)
    (h2 : ord E (2 : E) = (0 : WithTop ℤ))
    (psiE : LocalAddCharData E) (w d : ℕ)
    (hcond : psiE.conductor = (w : ℤ) - 1)
    (q : E) (hq : q ∈ lattice E (-((w : ℤ) + d)))
    (hx : ord E x = ((-(S : ℤ)) : WithTop ℤ))
    (hgap : w + 2 * d ≤ R + S) :
    psiE.character (-(q ^ 2 / ((2 : E) * x))) =
      psiE.character (-(q ^ 2 /
        ((2 : E) * concreteStationaryXnu E e he h3 R S hprec
          pi hpi den hden))) := by
  apply negative_quadratic_phase_independent_of_denominator
    E psiE w d R S hcond q x
      (concreteStationaryXnu E e he h3 R S hprec pi hpi den hden)
      hq hx
  · exact concreteStationaryXnu_ord E e he h3 R S hprec pi hpi den hden h2
  · exact prescribed_denominator_congruent_concrete
      E e he h3 R S hprec pi hpi den hden x z hz hcoord h2
  · exact h2
  · exact_mod_cast hgap

end GL3LLC.StationaryPrescribedDenominatorTransport
