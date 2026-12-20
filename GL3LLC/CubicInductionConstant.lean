import GL3LLC.ArtinRankOne
import GL3LLC.ArtinTraceCharacter
import GL3LLC.CubicFixedFieldConjugation
import GL3LLC.ClassicalThreePointRepresentations
import GL3LLC.ClassicalInductionTransport

/-!
# The Artin root number of a cubic embedding action

For a transitive action on three points, compare its permutation representation
with its sign line. In the noncyclic case the actual sign kernel fixes a
quadratic local field. A cubic character transported to that field has root
number one by the quadratic-extension calculation. Equal-dimension induction
then compares the two induced lines. This gives the representation-theoretic
step of `lem:sep-induction-constant`.
-/

namespace GL3LLC.CubicInductionConstant

open LanglandsFirstMainLemma FiniteGaloisRepresentations ClassicalArtinLocalConstants
open CubicDiscriminantFixedField CubicFixedFieldConjugation ArtinRankOne
open ArtinTraceCharacter ClassicalThreePointRepresentations CubicEmbeddingRepresentation
open scoped Classical

noncomputable section

variable (F L : Type) [Field F] [Field L]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra F L] [Module.Finite F L] [IsGalois F L]

/-- Inducing an actual subgroup character gives the same root number as
inducing the corresponding character over the fixed field. -/
theorem rootNumber_ind_fixedField (psi : LocalAddCharData F)
    (H : Subgroup (L ≃ₐ[F] L)) (eta : H →* ℂˣ) :
    letI := Fintype.ofFinite (L ≃ₐ[F] L)
    rootNumber F L psi (indRep H.subtype (lineRep eta)) =
      rootNumber F L psi (indRep (AlgEquiv.restrictScalarsHom F)
        (lineRep (fixedFieldCharacter F L H eta))) := by
  letI := Fintype.ofFinite (L ≃ₐ[F] L)
  let i : (L ≃ₐ[fixedField F L H] L) →* (L ≃ₐ[F] L) :=
    AlgEquiv.restrictScalarsHom F
  let e := fixedFieldGroupEquiv F L H
  have hi : i.comp e.toMonoidHom = H.subtype := by
    ext h x
    rfl
  have hc : (fixedFieldCharacter F L H eta).comp e.toMonoidHom = eta := by
    apply MonoidHom.ext
    intro h
    exact congrArg eta (e.symm_apply_apply h)
  obtain ⟨iso⟩ := ClassicalInductionTransport.indRep_reindex i e
    (lineRep (fixedFieldCharacter F L H eta))
  rw [hi, resRep_lineRep, hc] at iso
  exact rootNumber_iso F L psi _ _ iso

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension F L]

/-- The induced order-three line and the induced trivial line have equal
root number. The inversion law comes from the three-point action. -/
theorem rootNumber_ind_cube_eq_ind_one
    (psi : LocalAddCharData F) (h2 : (2 : F) ≠ 0)
    (H : Subgroup (L ≃ₐ[F] L)) [H.Normal] (hindex : H.index = 2)
    (eta : H →* ℂˣ) (heta : ∀ h : H, eta h ^ 3 = 1)
    (hconj : ∀ g : L ≃ₐ[F] L, g ∉ H → ∀ h h' : H,
      (h' : L ≃ₐ[F] L) = g * (h : L ≃ₐ[F] L) * g⁻¹ → eta h' = (eta h)⁻¹) :
    letI := Fintype.ofFinite (L ≃ₐ[F] L)
    rootNumber F L psi (indRep H.subtype (lineRep eta)) =
      rootNumber F L psi (indRep H.subtype (lineRep (1 : H →* ℂˣ))) := by
  letI := Fintype.ofFinite (L ≃ₐ[F] L)
  letI := fixedFieldValuativeRel F L H
  letI := fixedFieldTopology F L H
  letI := (fixedField_localField F L H).1
  letI : ValuativeExtension F (fixedField F L H) := (fixedField_localField F L H).2.1
  obtain ⟨g, hg, _⟩ := exists_nontrivial_fixedFieldAutomorphism F L H hindex
  let etaT := fixedFieldCharacter F L H eta
  let psiT := traceAddCharData F (fixedField F L H) psi
  have htrace := traceAddCharData_apply F (fixedField F L H) psi
  have hbase := reciprocityCharacter_trivial_on_base F L H eta heta g (hconj g hg)
  have hroot := rootNumber_line_eq_one_of_quadratic_base_trivial F (fixedField F L H) L
    (fixedField_finrank_eq_two F L H hindex) h2 etaT
    (fixedFieldCharacter_cube F L H eta heta) hbase psi psiT htrace
  have hind := rootNumber_induction_equal_dim F (fixedField F L H) L psi psiT htrace
    (lineRep etaT) (lineRep (1 : (L ≃ₐ[fixedField F L H] L) →* ℂˣ))
    (by rw [lineRep_finrank, lineRep_finrank])
  rw [rootNumber_line_one, hroot, mul_one, mul_one] at hind
  rw [rootNumber_ind_fixedField F L psi H eta, rootNumber_ind_fixedField F L psi H 1]
  exact hind

/-- Comparison for every genuine transitive action on three points,
including actions with nontrivial kernel. -/
theorem rootNumber_perm_eq_sign (psi : LocalAddCharData F) (h2 : (2 : F) ≠ 0)
    (X : Type) [Fintype X] [MulAction (L ≃ₐ[F] L) X]
    [MulAction.IsPretransitive (L ≃ₐ[F] L) X] (hcard : Fintype.card X = 3) :
    rootNumber F L psi (permRep (L ≃ₐ[F] L) X) =
      rootNumber F L psi (lineRep (permutationSign (L ≃ₐ[F] L) X)) := by
  letI := Fintype.ofFinite (L ≃ₐ[F] L)
  obtain ⟨hcyc, hnon⟩ := three_point_representation_decomposition (L ≃ₐ[F] L) X hcard
  by_cases hs : permutationSign (L ≃ₐ[F] L) X = 1
  · obtain ⟨eta, heta, ⟨iso⟩⟩ := hcyc hs
    rw [rootNumber_iso F L psi _ _ iso, rootNumber_sum, rootNumber_sum,
      rootNumber_line_mul_inverse_eq_one F L psi eta heta, hs, mul_one]
  · obtain ⟨eta, heta, hindex, ⟨iso⟩, ⟨isoOne⟩, hconj⟩ := hnon hs
    have hind := rootNumber_ind_cube_eq_ind_one F L psi h2
      (permutationSign (L ≃ₐ[F] L) X).ker hindex eta
      (cube_eq_one_of_orderOf_eq_three eta heta) hconj
    rw [rootNumber_iso F L psi _ _ iso, rootNumber_sum, rootNumber_line_one,
      one_mul, hind, rootNumber_iso F L psi _ _ isoOne, rootNumber_sum,
      rootNumber_line_one, one_mul]

/-- Specialization to the action on all embeddings of a separable cubic
field in an actual finite Galois overfield. -/
theorem rootNumber_embeddings_eq_sign
    (E : Type) [Field E] [Algebra F E] [Algebra E L] [IsScalarTower F E L]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    (psi : LocalAddCharData F) (h2 : (2 : F) ≠ 0) (hdeg : Module.finrank F E = 3) :
    rootNumber F L psi (embeddingRepresentation F E L) =
      rootNumber F L psi (lineRep (permutationSign (L ≃ₐ[F] L) (E →ₐ[F] L))) :=
  rootNumber_perm_eq_sign F L psi h2 (E →ₐ[F] L) (card_embeddings_eq_three F E L hdeg)

end

end GL3LLC.CubicInductionConstant
