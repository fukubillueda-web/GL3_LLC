import LanglandsFirstMainLemma.Basic.CharacterConductorExistence
import LanglandsFirstMainLemma.LocalField.Extension

/-!
# The actual trace-pullback additive character

A finite separable valuative extension of local fields supplies the
continuous trace pullback and its exact conductor canonically. Its
nontriviality follows from surjectivity of the field trace.
-/

namespace GL3LLC.ArtinTraceCharacter

open LanglandsFirstMainLemma

variable (F T : Type*) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]
  [Algebra.IsSeparable F T]

/-- A nontrivial local additive character remains nontrivial after trace
pullback along a finite separable extension. -/
theorem compTrace_ne_one (psiF : LocalAddCharData F) :
    (psiF.character.compTrace : ContinuousAddChar T) ≠ 1 := by
  intro h
  apply psiF.character_ne_one
  apply ContinuousAddChar.ext
  intro x
  obtain ⟨y, rfl⟩ := Algebra.trace_surjective F T x
  exact DFunLike.congr_fun h y

/-- The canonical exact-conductor datum of the actual trace pullback. -/
noncomputable def traceAddCharData (psiF : LocalAddCharData F) :
    LocalAddCharData T :=
  canonicalLocalAddCharData T psiF.character.compTrace (compTrace_ne_one F T psiF)

@[simp]
theorem traceAddCharData_character (psiF : LocalAddCharData F) :
    (traceAddCharData F T psiF).character = psiF.character.compTrace :=
  rfl

/-- Trace compatibility is an identity of the constructed character,
with no assumed conductor or compatibility certificate. -/
@[simp]
theorem traceAddCharData_apply (psiF : LocalAddCharData F) (x : T) :
    (traceAddCharData F T psiF).character x =
      psiF.character (Algebra.trace F T x) :=
  rfl

end GL3LLC.ArtinTraceCharacter
