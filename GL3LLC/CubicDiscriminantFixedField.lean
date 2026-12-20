import LanglandsSecondMainLemma.Basic.IntermediateCompleteness
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Index

/-!
# The actual fixed field of the cubic sign kernel

The interface is stated for a normal subgroup of index two, so it applies
directly to the kernel of the actual permutation sign. The field, its
local structures, and both Galois-group maps are the actual fixed-field
constructions. No local-field or Galois-theory certificate is assumed.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicDiscriminantFixedField

noncomputable section

variable (F L : Type*) [Field F] [Field L] [Algebra F L]

/-- The actual intermediate field fixed by the sign kernel, or by any
specified subgroup of the Galois group. -/
abbrev fixedField (H : Subgroup (L ≃ₐ[F] L)) : IntermediateField F L :=
  IntermediateField.fixedField H

section LocalStructures

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension F L] [Module.Finite F L]

/-- The valuation relation restricted from the actual top local field. -/
@[implicit_reducible]
def fixedFieldValuativeRel (H : Subgroup (L ≃ₐ[F] L)) :
    ValuativeRel (fixedField F L H) :=
  LanglandsSecondMainLemma.Basic.intermediateFieldValuativeRel (fixedField F L H)

/-- The canonical topology of the restricted valuation. -/
@[implicit_reducible]
def fixedFieldTopology (H : Subgroup (L ≃ₐ[F] L)) :
    TopologicalSpace (fixedField F L H) :=
  LanglandsSecondMainLemma.Basic.intermediateFieldTopology (fixedField F L H)

/-- The fixed field is an actual nonarchimedean local field, with both
edges of its tower compatible with the restricted valuation. -/
theorem fixedField_localField (H : Subgroup (L ≃ₐ[F] L)) :
    letI := fixedFieldValuativeRel F L H
    letI := fixedFieldTopology F L H
    IsNonarchimedeanLocalField (fixedField F L H) ∧
      ValuativeExtension F (fixedField F L H) ∧
      ValuativeExtension (fixedField F L H) L := by
  exact ⟨LanglandsSecondMainLemma.Basic.intermediateField_isNonarchimedeanLocalField
      (fixedField F L H),
    LanglandsSecondMainLemma.Basic.intermediateField_lowerValuativeExtension
      (fixedField F L H),
    LanglandsSecondMainLemma.Basic.intermediateField_upperValuativeExtension
      (fixedField F L H)⟩

end LocalStructures

variable [FiniteDimensional F L]

/-- The kernel itself is the actual Galois group over its fixed field. -/
def fixedFieldGroupEquiv (H : Subgroup (L ≃ₐ[F] L)) :
    H ≃* (L ≃ₐ[fixedField F L H] L) :=
  IntermediateField.subgroupEquivAlgEquiv H

/-- Forgetting the fixed-field scalars recovers the original inclusion
of the kernel in the full Galois group. -/
@[simp]
theorem fixedFieldGroupEquiv_restrictScalars
    (H : Subgroup (L ≃ₐ[F] L)) (h : H) :
    (fixedFieldGroupEquiv F L H h).restrictScalars F = (h : L ≃ₐ[F] L) := by
  rfl

/-- The corresponding group-homomorphism equation used for induction
along the actual subgroup inclusion. -/
theorem fixedFieldGroupEquiv_comp_inclusion (H : Subgroup (L ≃ₐ[F] L)) :
    (MulSemiringAction.toAlgAut (L ≃ₐ[fixedField F L H] L) F L).comp
      (fixedFieldGroupEquiv F L H).toMonoidHom = H.subtype := by
  ext h x
  rfl

variable [IsGalois F L]

/-- An index-two normal subgroup has an actual quadratic fixed field. -/
theorem fixedField_finrank_eq_two
    (H : Subgroup (L ≃ₐ[F] L)) [H.Normal] (hindex : H.index = 2) :
    Module.finrank F (fixedField F L H) = 2 := by
  calc
    Module.finrank F (fixedField F L H) =
        Nat.card (fixedField F L H ≃ₐ[F] fixedField F L H) :=
      (IsGalois.card_aut_eq_finrank F (fixedField F L H)).symm
    _ = Nat.card ((L ≃ₐ[F] L) ⧸ H) :=
      Nat.card_congr (IsGalois.normalAutEquivQuotient H).symm.toEquiv
    _ = H.index := rfl
    _ = 2 := hindex

/-- Restricting an actual top-field automorphism to the fixed field. -/
def fixedFieldAutomorphism (H : Subgroup (L ≃ₐ[F] L)) [H.Normal]
    (g : L ≃ₐ[F] L) : fixedField F L H ≃ₐ[F] fixedField F L H :=
  AlgEquiv.restrictNormalHom (fixedField F L H) g

/-- The restriction is nontrivial precisely outside the defining kernel. -/
theorem fixedFieldAutomorphism_ne_one
    (H : Subgroup (L ≃ₐ[F] L)) [H.Normal]
    (g : L ≃ₐ[F] L) (hg : g ∉ H) : fixedFieldAutomorphism F L H g ≠ 1 := by
  intro h
  apply hg
  have hker : g ∈ (AlgEquiv.restrictNormalHom (fixedField F L H)).ker := h
  rw [IntermediateField.restrictNormalHom_ker,
    IntermediateField.fixingSubgroup_fixedField] at hker
  exact hker

/-- Index two supplies an actual automorphism outside the kernel and
hence the nontrivial automorphism of the quadratic fixed field. -/
theorem exists_nontrivial_fixedFieldAutomorphism
    (H : Subgroup (L ≃ₐ[F] L)) [H.Normal] (hindex : H.index = 2) :
    ∃ g : L ≃ₐ[F] L, g ∉ H ∧ fixedFieldAutomorphism F L H g ≠ 1 := by
  obtain ⟨g, hg, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hindex
  exact ⟨g, hg, fixedFieldAutomorphism_ne_one F L H g hg⟩

end

end GL3LLC.CubicDiscriminantFixedField
