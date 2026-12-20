import GL3LLC.MixedStrictStationaryQC
import Mathlib.Tactic

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryAboveDepthCompletion

theorem norm_phase_trivial_above_coefficient_depth
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E] [FiniteDimensional F E]
    (hres : residueDegree F E = 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (d j : Nat) (hdj : d < j)
    (c : F) (hc : ord F c = ((-(d : Int)) : WithTop Int))
    (x : E) (hx : x ∈ lattice E (j : Int)) :
    psiF.character (c * Algebra.norm F x) = 1 := by
  have hcMem : c ∈ lattice F (-(d : Int)) := by
    rw [mem_lattice, hc]
    simp
  have hnorm : Algebra.norm F x ∈ lattice F (j : Int) := by
    rw [mem_lattice, ord_norm, hres, one_nsmul]
    exact (show ((j : Int) : WithTop Int) ≤ ord E x by
      simpa [mem_lattice] using hx)
  have hprod :
      c * Algebra.norm F x ∈ lattice F (-(d : Int) + (j : Int)) :=
    mul_mem_lattice F hcMem hnorm
  have hdepth : (1 : Int) ≤ -(d : Int) + (j : Int) := by
    omega
  have hprod1 : c * Algebra.norm F x ∈ lattice F 1 :=
    lattice_antitone F hdepth hprod
  apply psiF.isConductor.trivial
  simpa [hcondF] using hprod1

theorem exists_zero_qc_above_coefficient_depth
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E] [FiniteDimensional F E]
    (hres : residueDegree F E = 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E)
    (w d j : Nat) (hdj : d < j)
    (c : F) (hc : ord F c = ((-(d : Int)) : WithTop Int)) :
    ∃ q_c : E,
      q_c ∈ lattice E (-((w : Int) + d)) ∧
      ∀ x : E, x ∈ lattice E (j : Int) →
        psiE.character (q_c * x) =
          psiF.character (c * Algebra.norm F x) := by
  refine ⟨0, by simp, ?_⟩
  intro x hx
  have htriv :=
    norm_phase_trivial_above_coefficient_depth
      F E hres psiF hcondF d j hdj c hc x hx
  simpa using htriv.symm

end GL3LLC.StationaryAboveDepthCompletion
