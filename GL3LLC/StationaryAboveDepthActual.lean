import GL3LLC.StationaryAboveDepthFinal
import GL3LLC.StationaryAboveDepthCompletion

open LanglandsFirstMainLemma
open scoped LaurentSeries

namespace GL3LLC.StationaryAboveDepthActual

open GL3LLC.CubicStationaryArithmetic
open GL3LLC.CorrectionCharacter
open GL3LLC.FormalResidue
open GL3LLC.ResidualCharThree
open GL3LLC.StationaryAboveDepthFinal
open GL3LLC.StationaryAboveDepthCompletion

/-- Above the coefficient depth, zero is the norm-dual coefficient and
both sides of the stationary identity are one.  The formal hypotheses
are precisely the order and cube properties of the canonical model.
The displayed field denominator is the actual Teichmuller parameter plus
the image of the base coefficient. -/
theorem zero_qc_actual_stationary_identity_above_depth
    (F E : Type*) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E]
    [Module.Free F E] [Module.Finite F E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    (hres : residueDegree F E = 1)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (psi0 : FiniteAddChar (ZMod 3))
    (w m d : ℕ) (hprime : ¬ 3 ∣ m) (hdj : d < statDepth m w d)
    (pi : ringOfIntegers E) (a : ResidueField E) (ha : a ≠ 0)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (A W C D : (ResidueField E)⸨X⸩)
    (hA0 : A ≠ 0) (hC0 : C ≠ 0) (hD0 : D ≠ 0)
    (hAord : A.order = 0) (hCord : C.order = -(d : ℤ))
    (hDord : D.order = (w : ℤ)) (hAW : A ^ 3 = W) :
    (0 : E) ∈ lattice E (-((w : ℤ) + d)) ∧
      (∀ x : E, x ∈ lattice E (statDepth m w d : ℤ) →
        psiE.character ((0 : E) * x) =
          psiF.character (c * Algebra.norm F x)) ∧
      correctionValue (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
        (actualNegativeCorrectionCoefficient (m : ℤ) a W D)
        (phase (m : ℤ) a C) = 1 ∧
      (psiE.character (-((0 : E) ^ 2 /
        ((2 : E) * ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
          algebraMap F E c)))) : ℂ) =
        (correctionValue (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
          (actualNegativeCorrectionCoefficient (m : ℤ) a W D)
          (phase (m : ℤ) a C) : ℂ) := by
  have hdual : ∀ x : E, x ∈ lattice E (statDepth m w d : ℤ) →
      psiE.character ((0 : E) * x) =
        psiF.character (c * Algebra.norm F x) := by
    intro x hx
    simpa using (norm_phase_trivial_above_coefficient_depth
      F E hres psiF hcondF d (statDepth m w d) hdj c hc x hx).symm
  have hformal := correctionValue_eq_one_above_stationary_depth
    psi0 m w d hprime a ha A W C D hA0 hC0 hD0 hAord hCord hDord hAW hdj
  refine ⟨by simp, hdual, hformal, ?_⟩
  rw [hformal]
  simp

end GL3LLC.StationaryAboveDepthActual
