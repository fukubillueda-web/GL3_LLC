import GL3LLC.LocalWeilGalois
import GL3LLC.CubicWeilParameter

/-!
# The sign of induction for a Galois extension of odd degree

Every automorphism of the normal overfield restricts along each embedding
to an automorphism of the original extension. Raising to the extension
degree therefore fixes each point. In odd degree the sign must be trivial,
so the corrected Weil parameter agrees with ordinary induction.
-/

open LanglandsFirstMainLemma

namespace GL3LLC

open FiniteGaloisRepresentations CubicEmbeddingRepresentation CubicNormalOverfield
open CubicInductionConstant LocalWeil MonomialInduction
open scoped Classical CubicNormalOverfield

variable (F E : Type) [Field F] [Field E] [Algebra F E] [Module.Finite F E] [IsGalois F E]

/-- The permutation action on the embeddings of an odd-degree Galois
extension into any overfield has trivial sign. -/
theorem CubicEmbeddingRepresentation.permutationSign_eq_one_of_odd
    (L : Type) [Field L] [Algebra F L] (hodd : Odd (Module.finrank F E)) :
    permutationSign (L ≃ₐ[F] L) (E →ₐ[F] L) = 1 := by
  apply MonoidHom.ext
  intro g
  have hp : MulAction.toPermHom (L ≃ₐ[F] L) (E →ₐ[F] L) (g ^ Module.finrank F E) = 1 := by
    apply Equiv.ext
    intro f
    letI : Algebra E L := f.toAlgebra
    letI : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
    let r : (L ≃ₐ[F] L) →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
    have hr : r (g ^ Module.finrank F E) = 1 := by
      rw [map_pow, ← IsGalois.card_aut_eq_finrank F E]
      exact pow_card_eq_one'
    apply AlgHom.ext
    intro x
    change (g ^ Module.finrank F E) (f x) = f x
    have he : f (r (g ^ Module.finrank F E) x) = (g ^ Module.finrank F E) (f x) :=
      AlgEquiv.restrictNormal_commutes _ E x
    rw [← he, hr]
    rfl
  have hs : permutationSign (L ≃ₐ[F] L) (E →ₐ[F] L) g ^ Module.finrank F E = 1 := by
    rw [← map_pow]
    simp only [permutationSign, MonoidHom.comp_apply, hp, map_one]
  obtain ⟨k, hk⟩ := hodd
  rw [hk, pow_succ, pow_mul, permutationSign_sq, one_pow, one_mul] at hs
  exact hs

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The discriminant character is trivial in the odd Galois case. -/
theorem CubicInductionConstant.discriminantDet_eq_one_of_odd
    (hodd : Odd (Module.finrank F E)) : discriminantDet F E = 1 := by
  unfold discriminantDet
  rw [determinantCharacter_ind_one F E (overfield F E),
    permutationSign_eq_one_of_odd F E (overfield F E) hodd, map_one]

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E]

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [ValuativeExtension F E] in
/-- Triviality of the sign on the actual Weil action. -/
theorem LocalWeil.permutationSign_points_of_odd (hodd : Odd (Module.finrank F E)) :
    permutationSign (W F) (Points F E) = 1 := by
  apply MonoidHom.ext
  intro g
  have hp : MulAction.toPermHom (W F) (Points F E) g =
      MulAction.toPermHom (overfield F E ≃ₐ[F] overfield F E) (Points F E)
        (toClosureGroup F E g) := by
    apply Equiv.ext
    intro f
    rfl
  have h := DFunLike.congr_fun (permutationSign_eq_one_of_odd F E (overfield F E) hodd)
    (toClosureGroup F E g)
  simpa only [permutationSign, MonoidHom.comp_apply, hp, MonoidHom.one_apply] using h

/-- The determinant is the restriction of the inducing character to base scalars. -/
theorem LocalWeil.determinant_induced_of_odd (hodd : Odd (Module.finrank F E))
    (χ : ContinuousQuasiChar E) (g : W F) :
    determinantCharacter (induced F E χ) g =
      χ (Units.map (algebraMap F E).toMonoidHom (recMap F g)) := by
  rw [induced, Frame.determinantCharacter_rep, permutationSign_points_of_odd F E hodd,
    MonoidHom.one_apply, one_mul, ← recMap_transfer F E (frame F E) rfl g, map_prod]
  rfl

/-- No determinant correction is necessary for an odd-degree Galois extension. -/
theorem CubicWeil.sigma_eq_induced_of_odd (hodd : Odd (Module.finrank F E))
    (χ : ContinuousQuasiChar E) : CubicWeil.sigma F E χ = induced F E χ := by
  rw [CubicWeil.sigma, discriminantDet_eq_one_of_odd F E hodd, lift_one, twist_one]

end GL3LLC
