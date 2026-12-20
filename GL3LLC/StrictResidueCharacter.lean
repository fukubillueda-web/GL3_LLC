import GL3LLC.CubicResidueData
import GL3LLC.CorrectionFieldJetsCanonical
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The standard residue character in the strict comparison

The normalization of the local character on the base ring of integers
determines the residue character in every totally ramified cubic extension.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicResidueData

open ResidualCharThree

/-- The standard complex additive character of the prime field. -/
noncomputable def standardPsi0 : FiniteAddChar (ZMod 3) := ZMod.stdAddChar

theorem standardPsi0_apply (x : ZMod 3) :
    standardPsi0 x = Complex.exp (2 * Real.pi * Complex.I * x.val / 3) := by
  rw [standardPsi0, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  norm_num

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]

/-- On the base ring of integers the character is the standard
absolute-trace character of the reduction. -/
def NormalizedPsi (ψ : LocalAddCharData F) : Prop :=
  ∀ x : ringOfIntegers F, (ψ.character (x : F) : ℂ) =
    absoluteTraceAddCharThree (ResidueField F) standardPsi0 (residueMap F x)

theorem basePsi_eq_standard (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hnorm : NormalizedPsi F ψ) :
    basePsi F ψ hψ = absoluteTraceAddCharThree (ResidueField F) standardPsi0 := by
  apply basePsi_eq
  intro z
  simpa only [residueMap_teichmuller] using hnorm (teichmuller F z)

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E] [CharP (ResidueField E) 3]

/-- The compatibility required by the strict comparison follows from
the base normalization and functoriality of the absolute trace. -/
theorem strict_compatibility (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hnorm : NormalizedPsi F ψ) (z : ResidueField F) :
    absoluteTraceAddCharThree (ResidueField E) standardPsi0 (commonResidue F E hdeg hres z) =
      basePsi F ψ hψ z := by
  rw [basePsi_eq_standard F ψ hψ hnorm]
  exact congrArg Units.val
    (CorrectionFieldJets.canonicalResidueCharacterCompatibility_of_cubic_totally_ramified
      F E hdeg hres inferInstance inferInstance standardPsi0 z)

/-- Equivalently, the character transported from the base is the
standard absolute-trace character on the extension residue field. -/
theorem extensionPsi_eq_standard (hdeg : Module.finrank F E = 3)
    (hres : residueDegree F E = 1) (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
    (hnorm : NormalizedPsi F ψ) :
    extensionPsi F E hdeg hres ψ hψ =
      absoluteTraceAddCharThree (ResidueField E) standardPsi0 := by
  ext y
  obtain ⟨z, rfl⟩ := (commonResidue F E hdeg hres).surjective y
  rw [extensionPsi_compat, strict_compatibility F E hdeg hres ψ hψ hnorm]

end GL3LLC.CubicResidueData
