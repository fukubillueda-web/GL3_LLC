import GL3LLC.UnramifiedRectifier

/-!
# Regularity and norm pullback in cyclic cubic extensions

An extension of the inducing Weil character is automatically smooth.
By reciprocity it would give a norm pullback. In the absence of such a
pullback the cubic induction is irreducible, so the Galois stabilizer
of the character is trivial.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CubicEmbeddingRepresentation CubicNormalOverfield
open scoped Classical CubicNormalOverfield

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]

/-- A character of a cyclic cubic extension is regular exactly when
it does not factor through the norm to the base field. -/
theorem regular_iff_ne_compNorm (hdeg : Module.finrank F L = 3)
    (ξ : ContinuousQuasiChar L) :
    Regular F L ξ ↔ ∀ ν : ContinuousQuasiChar F, ξ ≠ ν.compNorm := by
  refine ⟨regular_ne_compNorm F L hdeg ξ, fun h => ?_⟩
  apply regular_of_irreducible_induced F L ξ
  refine ⟨(frame F L).irreducible_of_no_extension (lift L ξ)
    (card_embeddings_eq_three F L (overfield F L) hdeg) ?_, ?_⟩
  · intro φ hφ
    obtain ⟨ν, hν⟩ := norm_of_extension F L ξ φ hφ
    exact h ν hν.symm
  · rw [induced_finrank, hdeg]
    decide

end GL3LLC.LocalWeil
