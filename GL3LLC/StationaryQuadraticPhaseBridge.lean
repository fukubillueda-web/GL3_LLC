import GL3LLC.StrictStationaryCoordinates
import GL3LLC.StrictStationaryLaurentCoordinates
import Mathlib.Tactic

open scoped BigOperators LaurentSeries PowerSeries
open LanglandsFirstMainLemma

namespace GL3LLC.StationaryQuadraticPhaseBridge

theorem quotient_class_eq_implies_delta
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (w d j : ℤ) (hjd : j ≤ d + 1)
    (q Q : E)
    (hq : q ∈ lattice E ((1 - w) - (d + 1)))
    (hQ : Q ∈ lattice E ((1 - w) - (d + 1)))
    (hclass :
      latticeQuotientMk E (sub_le_sub_left hjd (1 - w)) ⟨q, hq⟩ =
      latticeQuotientMk E (sub_le_sub_left hjd (1 - w)) ⟨Q, hQ⟩) :
    Q - q ∈ lattice E (1 - w - j) := by
  exact (latticeQuotientMk_eq_mk_iff E
    (sub_le_sub_left hjd (1 - w))).1 hclass.symm

theorem quotient_class_eq_implies_quadratic_phase
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (psiE : LocalAddCharData E)
    (w d S j : ℤ)
    (hcond : psiE.conductor = w - 1)
    (hjd : j ≤ d + 1)
    (q Q xnu : E)
    (hq : q ∈ lattice E ((1 - w) - (d + 1)))
    (hQ : Q ∈ lattice E ((1 - w) - (d + 1)))
    (hclass :
      latticeQuotientMk E (sub_le_sub_left hjd (1 - w)) ⟨q, hq⟩ =
      latticeQuotientMk E (sub_le_sub_left hjd (1 - w)) ⟨Q, hQ⟩)
    (hxnu : ord E xnu = ((-S : ℤ) : WithTop ℤ))
    (h2 : ord E (2 : E) = (0 : WithTop ℤ))
    (hj : j ≤ S - w - d) :
    psiE.character (Q ^ 2 / ((2 : E) * xnu)) =
      psiE.character (q ^ 2 / ((2 : E) * xnu)) := by
  have hdelta : Q - q ∈ lattice E (1 - w - j) :=
    quotient_class_eq_implies_delta E w d j hjd q Q hq hQ hclass
  have hdepth : ((1 - w) - (d + 1) : ℤ) = -(w + d) := by ring
  have hq' : q ∈ lattice E (-(w + d)) := by
    rw [← hdepth]
    exact hq
  have hQ' : Q ∈ lattice E (-(w + d)) := by
    rw [← hdepth]
    exact hQ
  exact GL3LLC.StrictStationaryCoordinates.strict_qc_quadratic_correction_independent
    E psiE w d S j hcond q Q xnu hq' hQ' hdelta hxnu h2 hj

theorem quotient_class_eq_implies_negative_quadratic_phase
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (psiE : LocalAddCharData E)
    (w d S j : ℤ)
    (hcond : psiE.conductor = w - 1)
    (hjd : j ≤ d + 1)
    (q Q xnu : E)
    (hq : q ∈ lattice E ((1 - w) - (d + 1)))
    (hQ : Q ∈ lattice E ((1 - w) - (d + 1)))
    (hclass :
      latticeQuotientMk E (sub_le_sub_left hjd (1 - w)) ⟨q, hq⟩ =
      latticeQuotientMk E (sub_le_sub_left hjd (1 - w)) ⟨Q, hQ⟩)
    (hxnu : ord E xnu = ((-S : ℤ) : WithTop ℤ))
    (h2 : ord E (2 : E) = (0 : WithTop ℤ))
    (hj : j ≤ S - w - d) :
    psiE.character (-(Q ^ 2 / ((2 : E) * xnu))) =
      psiE.character (-(q ^ 2 / ((2 : E) * xnu))) := by
  have h := quotient_class_eq_implies_quadratic_phase
    E psiE w d S j hcond hjd q Q xnu hq hQ hclass hxnu h2 hj
  calc
    psiE.character (-(Q ^ 2 / ((2 : E) * xnu))) =
        (psiE.character (Q ^ 2 / ((2 : E) * xnu)))⁻¹ := by
          exact AddChar.map_neg_eq_inv psiE.character.toAddChar _
    _ = (psiE.character (q ^ 2 / ((2 : E) * xnu)))⁻¹ := congrArg Inv.inv h
    _ = psiE.character (-(q ^ 2 / ((2 : E) * xnu))) := by
          exact (AddChar.map_neg_eq_inv psiE.character.toAddChar _).symm

end GL3LLC.StationaryQuadraticPhaseBridge
