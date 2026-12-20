import GL3LLC.LaurentTraceFormula
import GL3LLC.LaurentRamification
import GL3LLC.FourierDt
import GL3LLC.ArtinTraceCharacter
import LanglandsFirstMainLemma.Delta.Elementary

/-!
# Trace compatibility of the Laurent residue character

Use the full frame of a Laurent series extension to identify the trace
residue in arbitrary degree. Pullback of the character for the differential
`dt` then amounts to scaling by the derivative of the embedded parameter.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.LaurentEmbedding.Extension

open HahnSeries

variable {k : Type} [Field k] (T : k⸨X⸩) (hT : 0 < T.order)

/-- The trace residue formula for arbitrary positive order, including inseparable
extensions. -/
theorem trace_residue_general (z : k⸨X⸩) :
    LaurentSupport.residue (Algebra.trace k⸨X⸩ (Extension T hT) (identify T hT z)) =
      LaurentSupport.residue (z * LaurentSeries.derivative k T) := by
  let e := Equiv.refl (Fin T.order.toNat)
  let b := basis T hT (identify T hT) (algebraMap_apply T hT)
  have hz : (frame T hT e).Realizes z (Algebra.leftMulMatrix b (identify T hT z)) := by
    apply frame_realizes
    intro i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    unfold b
    rw [basis_apply, ← map_mul, basis_repr]
    rfl
  have hh := frame_scalar T hT e (single 1 1)
  rw [embed_X] at hh
  have he := Frame.connection_residue _ hz hh
  have hd : (Matrix.scalar (Fin T.order.toNat) (single 1 1 : k⸨X⸩)).map
      (LaurentSeries.derivative k) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    simp [h]
  rw [hd, mul_one, ← Algebra.trace_eq_matrix_trace] at he
  exact he

end GL3LLC.LaurentEmbedding.Extension

namespace GL3LLC.Fourier

open LaurentEmbedding LaurentEmbedding.Extension ArtinTraceCharacter

private theorem dt_data_ext {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (φ ψ : LocalAddCharData F)
    (h : ∀ x, φ.character x = ψ.character x) : φ = ψ := by
  have e := ContinuousAddChar.ext h
  cases φ with
  | mk f a hf =>
    cases ψ with
    | mk g b hg =>
      change f = g at e
      subst g
      cases hf.unique hg
      rfl

/-- Pullback along the trace changes the differential by the derivative of `T`. -/
theorem trace_dt (k : Type) [Field k] [Finite k] (Ψ : FiniteAddChar k) (hΨ : Ψ ≠ 1)
    (T : k⸨X⸩) (hT : 0 < T.order) (hd : LaurentSeries.derivative k T ≠ 0) :
    letI := (separable_iff T hT).mpr hd
    traceAddCharData k⸨X⸩ (Extension T hT) (psiDt k Ψ hΨ) =
      scaleAddCharData k⸨X⸩ (psiDt k Ψ hΨ) (Units.mk0 (LaurentSeries.derivative k T) hd) := by
  letI := (separable_iff T hT).mpr hd
  apply dt_data_ext (F := k⸨X⸩)
  intro x
  apply Units.ext
  change ((psiDt k Ψ hΨ).character
    (Algebra.trace k⸨X⸩ (Extension T hT) (identify T hT x)) : ℂ) =
      ((psiDt k Ψ hΨ).character (LaurentSeries.derivative k T * x) : ℂ)
  rw [psiDt_apply, psiDt_apply, mul_comm (LaurentSeries.derivative k T)]
  exact congrArg Ψ (trace_residue_general T hT x)

end GL3LLC.Fourier
