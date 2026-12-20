import GL3LLC.StationaryDenominatorStability
import GL3LLC.StationaryActualDenominatorArithmetic
import Mathlib.Tactic

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryActualCoefficientStability

open GL3LLC.CubicStationaryArithmetic
open GL3LLC.StationaryDenominatorStability

theorem algebraMap_sub_mem_lattice_ramification_three
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (hram : ramificationIndex F E = 3)
    (a b : F) (t : Int)
    (h : a - b ∈ lattice F t) :
    algebraMap F E a - algebraMap F E b ∈ lattice E (3 * t) := by
  rw [← map_sub, mem_lattice, ord_algebraMap, hram]
  rw [mem_lattice] at h
  have hsmul := nsmul_le_nsmul_right h 3
  have hcoe :
      (((3 * t : Int)) : WithTop Int) =
        (3 : Nat) • ((t : Int) : WithTop Int) := by
    rw [← WithTop.coe_nsmul]
    norm_num
  rw [hcoe]
  exact hsmul

/-- The canonical finite approximation to c is already deep enough that
replacing c by it in x_nu = beta + c does not change the quadratic phase. -/
theorem actual_c_remainder_invisible_in_negative_quadratic_phase
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    (m w d : Nat)
    (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m)
    (hj : statDepth m w d ≤ d)
    (hram : ramificationIndex F E = 3)
    (psiE : LocalAddCharData E)
    (hcond : psiE.conductor = (w : Int) - 1)
    (q beta : E) (c cModel : F)
    (hq : q ∈ lattice E (-((w + d : Nat) : Int)))
    (hx : ord E (beta + algebraMap F E c) =
      ((-(S m d : Nat) : Int) : WithTop Int))
    (hy : ord E (beta + algebraMap F E cModel) =
      ((-(S m d : Nat) : Int) : WithTop Int))
    (hrem : c - cModel ∈
      lattice F (1 - (statDepth m w d : Int)))
    (h2 : ord E (2 : E) = (0 : WithTop Int)) :
    psiE.character
        (-(q ^ 2 / ((2 : E) * (beta + algebraMap F E c)))) =
      psiE.character
        (-(q ^ 2 / ((2 : E) * (beta + algebraMap F E cModel)))) := by
  let j : Nat := statDepth m w d
  let SN : Nat := S m d
  have hmaprem :
      algebraMap F E c - algebraMap F E cModel ∈
        lattice E (3 * (1 - (j : Int))) := by
    exact algebraMap_sub_mem_lattice_ramification_three
      F E hram c cModel (1 - (j : Int)) (by simpa [j] using hrem)
  have hxy :
      (beta + algebraMap F E c) -
          (beta + algebraMap F E cModel) ∈
        lattice E (3 * (1 - (j : Int))) := by
    simpa only [add_sub_add_left_eq_sub] using hmaprem
  let Rerr : Int := 3 * (1 - (j : Int)) + (SN : Int) - 1
  have hxy' :
      (beta + algebraMap F E c) -
          (beta + algebraMap F E cModel) ∈
        lattice E (Rerr + 1 - (SN : Int)) := by
    have hdepth :
        Rerr + 1 - (SN : Int) = 3 * (1 - (j : Int)) := by
      dsimp [Rerr]
      ring
    rw [hdepth]
    exact hxy
  have harith :=
    actual_c_remainder_quadratic_phase_depth hm hw hmw hm3w hprime hj
  have harithInt :
      (w : Int) + 2 * (d : Int) + 3 * (j : Int) ≤
        2 * (SN : Int) + 2 := by
    dsimp [j, SN]
    exact_mod_cast harith
  have hgap :
      (w : Int) + 2 * (d : Int) ≤ Rerr + (SN : Int) := by
    dsimp [Rerr]
    omega
  apply negative_quadratic_phase_independent_of_denominator
    E psiE (w : Int) (d : Int) Rerr (SN : Int)
      hcond q
      (beta + algebraMap F E c)
      (beta + algebraMap F E cModel)
  · simpa only [Nat.cast_add] using hq
  · simpa [SN] using hx
  · simpa [SN] using hy
  · exact hxy'
  · exact h2
  · exact hgap

end GL3LLC.StationaryActualCoefficientStability
