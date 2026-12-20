import GL3LLC.LocalWeilSmooth

/-!
# The Weil quotient of a finite Galois extension

With the same embedding used to include the upper Weil group,
projection onto the finite Galois group has precisely that image as
its kernel. The resulting quotient has order equal to the field degree.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [IsGalois F E]

/-- The embedding into the lower algebraic closure used by the inclusion. -/
def galoisEmbedding : E →ₐ[F] AlgebraicClosure F :=
  (closureEquiv F E).toAlgHom.comp (IsScalarTower.toAlgHom F E (AlgebraicClosure E))

theorem inclusion_range_eq_ker :
    (inclusion F E).range = (projection F E (galoisEmbedding F E)).ker := by
  apply Subgroup.ext
  intro g
  rw [MonoidHom.mem_range, in_range_iff, MonoidHom.mem_ker]
  constructor
  · intro h
    ext t
    apply (galoisEmbedding F E).injective
    exact (projection_apply F E (galoisEmbedding F E) g t).trans (h t)
  · intro h t
    have heq := projection_apply F E (galoisEmbedding F E) g t
    rw [h] at heq
    exact heq.symm

instance inclusion_range_normal : (inclusion F E).range.Normal := by
  rw [inclusion_range_eq_ker]
  infer_instance

/-- Restriction induces an isomorphism from the Weil quotient onto the
Galois group of the extension. -/
def inclusionQuotientEquiv : (W F ⧸ (inclusion F E).range) ≃* (E ≃ₐ[F] E) :=
  (QuotientGroup.quotientMulEquivOfEq (inclusion_range_eq_ker F E)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (projection_surjective F E
      (galoisEmbedding F E)))

@[simp]
theorem inclusionQuotientEquiv_mk (g : W F) :
    inclusionQuotientEquiv F E g = projection F E (galoisEmbedding F E) g := rfl

instance finite_inclusion_quotient : Finite (W F ⧸ (inclusion F E).range) :=
  Finite.of_equiv _ (inclusionQuotientEquiv F E).symm.toEquiv

theorem inclusion_range_index :
    (inclusion F E).range.index = Module.finrank F E := by
  rw [Subgroup.index_eq_card, Nat.card_congr (inclusionQuotientEquiv F E).toEquiv,
    IsGalois.card_aut_eq_finrank]

end
end GL3LLC.LocalWeil
