import GL3LLC.StrictStationaryCoordinates
import Mathlib.Tactic

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryDenominatorStability

theorem negative_quadratic_phase_independent_of_denominator
    (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (psiE : LocalAddCharData E)
    (w d R S : Int)
    (hcond : psiE.conductor = w - 1)
    (q x y : E)
    (hq : q ∈ lattice E (-(w + d)))
    (hx : ord E x = ((-S : Int) : WithTop Int))
    (hy : ord E y = ((-S : Int) : WithTop Int))
    (hxy : x - y ∈ lattice E (R + 1 - S))
    (h2 : ord E (2 : E) = (0 : WithTop Int))
    (hgap : w + 2 * d ≤ R + S) :
    psiE.character (-(q ^ 2 / ((2 : E) * x))) =
      psiE.character (-(q ^ 2 / ((2 : E) * y))) := by
  have hx0 : x ≠ 0 := by
    intro hz
    have htop : ord E x = (⊤ : WithTop Int) := by simp [hz]
    rw [hx] at htop
    exact (by simp : ((-S : Int) : WithTop Int) ≠ ⊤) htop
  have hy0 : y ≠ 0 := by
    intro hz
    have htop : ord E y = (⊤ : WithTop Int) := by simp [hz]
    rw [hy] at htop
    exact (by simp : ((-S : Int) : WithTop Int) ≠ ⊤) htop
  have h2ne : (2 : E) ≠ 0 := by
    intro hz
    rw [hz] at h2
    simp at h2
  have hq2 : q ^ 2 ∈ lattice E (-2 * (w + d)) := by
    simpa [pow_two, two_mul] using mul_mem_lattice E hq hq
  have hinv :
      ((2 : E) * x * y)⁻¹ ∈ lattice E (2 * S) := by
    rw [mem_lattice, ord_inv, ord_mul, ord_mul, h2, hx, hy]
    simpa [two_mul]
  have hprod1 :
      q ^ 2 * (x - y) ∈
        lattice E ((-2 * (w + d)) + (R + 1 - S)) :=
    mul_mem_lattice E hq2 hxy
  have hprod :
      (q ^ 2 * (x - y)) * ((2 : E) * x * y)⁻¹ ∈
        lattice E ((-2 * (w + d)) + (R + 1 - S) + 2 * S) :=
    mul_mem_lattice E hprod1 hinv
  have hdepth :
      1 - w ≤ (-2 * (w + d)) + (R + 1 - S) + 2 * S := by
    omega
  have hprod' :
      (q ^ 2 * (x - y)) * ((2 : E) * x * y)⁻¹ ∈
        lattice E (1 - w) :=
    lattice_antitone E hdepth hprod
  have htriv :
      psiE.character
        ((q ^ 2 * (x - y)) * ((2 : E) * x * y)⁻¹) = 1 := by
    have hc : -psiE.conductor ≤ (1 - w : Int) := by
      rw [hcond]
      omega
    exact psiE.isConductor.trivialOnLattice_iff.mpr hc _ hprod'
  have hdiff :
      -(q ^ 2 / ((2 : E) * x)) -
          (-(q ^ 2 / ((2 : E) * y))) =
        (q ^ 2 * (x - y)) * ((2 : E) * x * y)⁻¹ := by
    field_simp [h2ne, hx0, hy0]
    ring
  rw [show -(q ^ 2 / ((2 : E) * x)) =
      -(q ^ 2 / ((2 : E) * y)) +
        (-(q ^ 2 / ((2 : E) * x)) -
          (-(q ^ 2 / ((2 : E) * y)))) by ring,
    hdiff, ContinuousAddChar.map_add_eq_mul, htriv, mul_one]

end GL3LLC.StationaryDenominatorStability
