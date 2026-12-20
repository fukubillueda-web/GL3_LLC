import GL3LLC.ClassicalWeilReciprocity
import GL3LLC.MonomialTwist
import GL3LLC.MonomialSimple

/-!
# Induction from the Weil group of a finite separable extension

The points are the embeddings into the normal closure. The action factors
through the projection of W_F to that finite Galois group. The stabilizer
of the natural embedding is exactly the image of W_E, so a section gives
the usual induced representation in a coset basis.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open MonomialInduction CubicEmbeddingRepresentation CubicInductionConstant
open FiniteGaloisRepresentations CubicNormalOverfield CategoryTheory
open scoped Classical CubicNormalOverfield

noncomputable section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

def closureMap : overfield F E →ₐ[F] AlgebraicClosure F :=
  (closureEquiv F E).toAlgHom.comp (IntermediateField.val _)

def toClosureGroup : W F →* (overfield F E ≃ₐ[F] overfield F E) :=
  projection F (overfield F E) (closureMap F E)

abbrev Points := E →ₐ[F] overfield F E

scoped instance pointsAction : MulAction (W F) (Points F E) :=
  MulAction.compHom _ (toClosureGroup F E)

def base : Points F E := IsScalarTower.toAlgHom F E _

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension F E] in
theorem points_smul_apply (g : W F) (y : Points F E) (t : E) :
    (g • y) t = toClosureGroup F E g (y t) := rfl

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension F E] in
theorem base_projection (g : W F) (t : E) :
    closureMap F E ((g • base F E) t) =
      g.val (closureEquiv F E (algebraMap E (AlgebraicClosure E) t)) :=
  projection_apply F (overfield F E) (closureMap F E) g (base F E t)

theorem stabilizer_base (g : W F) :
    g • base F E = base F E ↔ ∃ h, inclusion F E h = g := by
  rw [in_range_iff]
  constructor
  · intro h t
    rw [← base_projection, h]
    rfl
  · intro h
    apply AlgHom.ext
    intro t
    apply (closureMap F E).injective
    exact (base_projection F E g t).trans (h t)

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension F E] in
theorem exists_transporter (y : Points F E) : ∃ g : W F, g • base F E = y := by
  obtain ⟨γ, hγ⟩ := exists_extension F E (overfield F E) y
  obtain ⟨g, hg⟩ := projection_surjective F (overfield F E) (closureMap F E) γ
  refine ⟨g, ?_⟩
  change (projection F (overfield F E) (closureMap F E) g).toAlgHom.comp (base F E) = y
  rw [hg]
  exact hγ

def frame : Frame (W F) (W E) (Points F E) where
  i := inclusion F E
  inj := inclusion_injective F E
  x := base F E
  stab := stabilizer_base F E
  s y := if y = base F E then 1 else (exists_transporter F E y).choose
  hs y := by
    split
    · rename_i h
      rw [one_smul, h]
    · exact (exists_transporter F E y).choose_spec
  hs0 := by simp

/-- The actual finite-dimensional Weil representation Ind(χ). -/
def induced (χ : ContinuousQuasiChar E) : FDRep ℂ (W F) :=
  (frame F E).rep (lift E χ)

theorem induced_finrank (χ : ContinuousQuasiChar E) :
    Module.finrank ℂ (induced F E χ) = Module.finrank F E := by
  rw [induced, Frame.finrank_rep]
  exact card_embeddings_eq_finrank F E (overfield F E)

/- The sign of the Weil permutation agrees with the finite Artin
determinant used in the lambda calculation. -/
omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension F E] in
theorem sign_eq_lift_det :
    permutationSign (W F) (Points F E) = lift F (discriminantDet F E) := by
  unfold discriminantDet
  rw [determinantCharacter_ind_one F E (overfield F E),
    lift_finite F (overfield F E) (closureMap F E)]
  apply MonoidHom.ext
  intro g
  have h : MulAction.toPermHom (W F) (Points F E) g =
      MulAction.toPermHom (overfield F E ≃ₐ[F] overfield F E) (Points F E)
        (projection F (overfield F E) (closureMap F E) g) := by
    apply Equiv.ext
    intro y
    rfl
  simp only [permutationSign, MonoidHom.comp_apply, h]

theorem determinant_induced (χ : ContinuousQuasiChar E) (g : W F) :
    determinantCharacter (induced F E χ) g =
      discriminantDet F E (recMap F g) *
        χ (Units.map (algebraMap F E).toMonoidHom (recMap F g)) := by
  rw [induced, Frame.determinantCharacter_rep, sign_eq_lift_det, lift_apply,
    ← recMap_transfer F E (frame F E) rfl g, map_prod]
  rfl

theorem twist_induced [IsTopologicalRing F] [IsModuleTopology F E]
    (χ : ContinuousQuasiChar E) (ν : ContinuousQuasiChar F) :
    Nonempty (twist (induced F E χ) (lift F ν) ≅ induced F E (χ * ν.compNorm)) := by
  rw [induced, induced, lift_mul, lift_compNorm]
  exact (frame F E).twist_rep_iso _ _

end
end GL3LLC.LocalWeil
