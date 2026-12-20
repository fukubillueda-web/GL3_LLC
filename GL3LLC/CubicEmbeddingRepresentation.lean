import GL3LLC.FiniteGaloisRepresentations
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# The permutation representation on actual cubic embeddings

The Galois group of `L/F` acts by composition on the actual embeddings
`E →ₐ[F] L`. Normal extension of embeddings proves transitivity, and
separability computes the number of embeddings. The representation is
the linearization of this action, with one basis vector per embedding.
-/

namespace GL3LLC.CubicEmbeddingRepresentation

noncomputable section

variable (F E L : Type) [Field F] [Field E] [Field L]
  [Algebra F E] [Algebra F L]

/-- Postcomposition by actual Galois automorphisms. -/
instance embeddingMulAction : MulAction (L ≃ₐ[F] L) (E →ₐ[F] L) where
  smul g f := g.toAlgHom.comp f
  one_smul f := by ext x; rfl
  mul_smul g h f := by ext x; rfl

@[simp]
theorem embedding_smul_apply (g : L ≃ₐ[F] L) (f : E →ₐ[F] L) (x : E) :
    (g • f) x = g (f x) := rfl

variable [Algebra E L] [IsScalarTower F E L] [Normal F L]

/-- Every actual embedding into the normal overfield extends to an
actual automorphism of that overfield. -/
theorem exists_extension (f : E →ₐ[F] L) :
    ∃ g : L ≃ₐ[F] L, g.toAlgHom.comp (IsScalarTower.toAlgHom F E L) = f := by
  let g := AlgEquiv.ofBijective (f.liftNormal L)
    (AlgHom.normal_bijective F L L (f.liftNormal L))
  refine ⟨g, ?_⟩
  ext x
  exact f.liftNormal_commutes L x

/-- The action on embeddings is transitive, by normal extension of
embeddings, without assuming any permutation-action certificate. -/
instance embeddingAction_pretransitive :
    MulAction.IsPretransitive (L ≃ₐ[F] L) (E →ₐ[F] L) := by
  apply (MulAction.isPretransitive_iff_base
    (G := L ≃ₐ[F] L) (IsScalarTower.toAlgHom F E L)).2
  intro f
  exact exists_extension F E L f

variable [FiniteDimensional F E] [Algebra.IsSeparable F E]

/-- The actual embedding set has the degree of the separable extension. -/
theorem card_embeddings_eq_finrank :
    Fintype.card (E →ₐ[F] L) = Module.finrank F E := by
  apply AlgHom.card_of_splits F E L
  intro x
  rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom F E L)
    (IsScalarTower.toAlgHom F E L).injective]
  exact (inferInstance : Normal F L).splits (IsScalarTower.toAlgHom F E L x)

/-- A separable cubic extension has exactly three embeddings in its
normal overfield. -/
theorem card_embeddings_eq_three (hdeg : Module.finrank F E = 3) :
    Fintype.card (E →ₐ[F] L) = 3 :=
  (card_embeddings_eq_finrank F E L).trans hdeg

/-- The actual finite-dimensional permutation representation on the
embedding basis. -/
def embeddingRepresentation : FDRep ℂ (L ≃ₐ[F] L) :=
  FiniteGaloisRepresentations.permRep (L ≃ₐ[F] L) (E →ₐ[F] L)

omit [Algebra E L] [IsScalarTower F E L] [Normal F L] [Algebra.IsSeparable F E] in
@[simp]
theorem embeddingRepresentation_single (g : L ≃ₐ[F] L)
    (f : E →ₐ[F] L) (c : ℂ) :
    (embeddingRepresentation F E L).ρ g (MonoidAlgebra.single f c) =
      MonoidAlgebra.single (g.toAlgHom.comp f) c :=
  FiniteGaloisRepresentations.permRep_single _ _ g f c

theorem embeddingRepresentation_finrank (hdeg : Module.finrank F E = 3) :
    Module.finrank ℂ (embeddingRepresentation F E L) = 3 := by
  rw [embeddingRepresentation, FiniteGaloisRepresentations.permRep_finrank]
  exact card_embeddings_eq_three F E L hdeg

end

end GL3LLC.CubicEmbeddingRepresentation
