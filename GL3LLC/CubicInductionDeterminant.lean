import GL3LLC.CubicLanglandsConstant
import Mathlib.LinearAlgebra.Determinant

/-!
# The determinant definition of the discriminant character

Compute the determinant of a finite permutation action in its point basis
and transport it through the actual isomorphism from the induced line.
-/

namespace GL3LLC.CubicInductionConstant

open LanglandsFirstMainLemma FiniteGaloisRepresentations ClassicalArtinLocalConstants
open CubicEmbeddingRepresentation CubicNormalOverfield CubicDiscriminantCharacter
open scoped Classical CubicNormalOverfield

noncomputable section

/-- The determinant character of an actual complex representation. -/
def determinantCharacter {G : Type} [Group G] (V : FDRep ℂ G) : G →* ℂˣ :=
  (LinearMap.det.comp V.ρ).toHomUnits

/-- Computing on the basis indexed by the action set gives its sign. -/
theorem determinantCharacter_permRep (G X : Type) [Group G] [Fintype X] [MulAction G X] :
    determinantCharacter (permRep G X) = permutationSign G X := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  let b := MonoidAlgebra.basis X ℂ
  let f : MonoidAlgebra ℂ X →ₗ[ℂ] MonoidAlgebra ℂ X := (permRep G X).ρ g
  have hb : f ∘ b = b ∘ (MulAction.toPermHom G X g) := by
    funext x
    simp only [Function.comp_apply, b, MonoidAlgebra.basis_apply]
    exact permRep_single G X g x 1
  have h := b.det_comp f b
  rw [hb, AlternatingMap.map_perm, b.det_self, mul_one, Units.smul_def,
    zsmul_eq_mul, mul_one] at h
  exact h.symm

variable (F E L : Type) [Field F] [Field E] [Field L]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  [Module.Finite F E] [Module.Finite F L] [IsGalois F L]

/-- The determinant of induction of the trivial line is the sign on
embeddings. The isomorphism uses the stabilizer of the given inclusion. -/
theorem determinantCharacter_ind_one :
    letI := Fintype.ofFinite (L ≃ₐ[F] L)
    determinantCharacter (indRep (AlgEquiv.restrictScalarsHom F)
      (lineRep (1 : (L ≃ₐ[E] L) →* ℂˣ))) = permutationSign (L ≃ₐ[F] L) (E →ₐ[F] L) := by
  letI := Fintype.ofFinite (L ≃ₐ[F] L)
  obtain ⟨iso⟩ := ind_one_iso_embeddings F E L
  rw [← determinantCharacter_permRep]
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change LinearMap.det ((indRep (AlgEquiv.restrictScalarsHom F)
    (lineRep (1 : (L ≃ₐ[E] L) →* ℂˣ))).ρ g) =
      LinearMap.det ((embeddingRepresentation F E L).ρ g)
  rw [FDRep.Iso.conj_ρ iso]
  exact (LinearMap.det_conj _ (FDRep.isoToLinearEquiv iso)).symm

end

section Local

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra F E] [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The discriminant character as in the paper, by reciprocity from
the actual determinant of induction of one over the normal closure. -/
noncomputable def discriminantDet : ContinuousQuasiChar F :=
  letI := Fintype.ofFinite (overfield F E ≃ₐ[F] overfield F E)
  reciprocityCharacter F (overfield F E) (determinantCharacter
    (indRep (AlgEquiv.restrictScalarsHom F)
      (lineRep (1 : (overfield F E ≃ₐ[E] overfield F E) →* ℂˣ))))

theorem discriminantDet_eq_basis (hchar : ringChar (ResidueField F) ≠ 2)
    {ι : Type} [Fintype ι] [dec : DecidableEq ι] (b : Module.Basis ι F E) :
    discriminantDet F E = ClassicalQuadraticNormCharacter.quadraticNormCharacter F hchar
      (Units.mk0 (Algebra.discr F b) (Algebra.discr_not_zero_of_basis F b)) := by
  have hdec : dec = Classical.typeDecidableEq ι := Subsingleton.elim _ _
  subst dec
  unfold discriminantDet
  rw [determinantCharacter_ind_one F E (overfield F E)]
  exact ClassicalFiniteReciprocity.reciprocity_sign_eq_quadraticNormCharacter
    F E (overfield F E) hchar ι b

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E]

/-- The determinant definition of delta agrees with the norm character
used in the explicit cubic calculations. -/
theorem discriminantDet_eq_discriminantCharacter
    (hchar : residueCharacteristic F = 3) (hres : residueDegree F E = 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) :
    discriminantDet F E = discriminantCharacter F E hchar hres pi hpi := by
  exact discriminantDet_eq_basis F E (residue_char_ne_two F hchar)
    (CubicDiscriminantSquareClass.uniformizerPowerBasis F E hres pi hpi).basis

/-- The induction lemma directly with delta = det Ind(1), for any
separable cubic extension of local fields of odd residue characteristic. -/
theorem langlandsConstant_eq_deltaFinite_det
    (hdeg : Module.finrank F E = 3) (hchar : ringChar (ResidueField F) ≠ 2)
    (psi : LocalAddCharData F) :
    let delta := canonicalLocalQuasiCharData F (discriminantDet F E)
    ∀ Gamma : AdmissibleGamma F delta psi,
      (langlandsConstant F E psi : ℂ) = deltaFinite delta psi Gamma := by
  unfold discriminantDet langlandsConstant
  rw [determinantCharacter_ind_one F E (overfield F E),
    lambdaOver_eq_sign F E (overfield F E) psi hchar hdeg]
  intro delta Gamma
  exact rootNumber_line F (overfield F E) psi _ Gamma

end Local

end GL3LLC.CubicInductionConstant
