import GL3LLC.CubicDiscriminantFixedField
import GL3LLC.ClassicalFiniteReciprocity
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Complex.Basic

/-!
# Actual conjugation over the sign-kernel fixed field

Conjugation is transported through the actual fixed-field Galois-group
equivalence. The transported cubic character and its inversion law are
proved directly from the corresponding subgroup character.
-/

namespace GL3LLC.CubicFixedFieldConjugation

open CubicDiscriminantFixedField

noncomputable section

variable (F L : Type) [Field F] [Field L] [Algebra F L]
  [FiniteDimensional F L]
  (H : Subgroup (L ≃ₐ[F] L)) [H.Normal]

/-- Actual conjugation on the Galois group over the fixed field. -/
def fixedFieldConjugation (g : L ≃ₐ[F] L) :
    (L ≃ₐ[fixedField F L H] L) →* (L ≃ₐ[fixedField F L H] L) :=
  (fixedFieldGroupEquiv F L H).toMonoidHom.comp
    ((MulAut.conjNormal g).toMonoidHom.comp
      (fixedFieldGroupEquiv F L H).symm.toMonoidHom)

/-- Forgetting the fixed-field scalars gives literal conjugation by `g`. -/
theorem fixedFieldConjugation_restrictScalars (g : L ≃ₐ[F] L)
    (h : L ≃ₐ[fixedField F L H] L) :
    AlgEquiv.restrictScalarsHom F (fixedFieldConjugation F L H g h) =
      g * AlgEquiv.restrictScalarsHom F h * g⁻¹ := by
  obtain ⟨h, rfl⟩ := (fixedFieldGroupEquiv F L H).surjective h
  change ((fixedFieldGroupEquiv F L H)
    (MulAut.conjNormal g ((fixedFieldGroupEquiv F L H).symm
      ((fixedFieldGroupEquiv F L H) h)))).restrictScalars F =
        g * ((fixedFieldGroupEquiv F L H h).restrictScalars F) * g⁻¹
  rw [MulEquiv.symm_apply_apply, fixedFieldGroupEquiv_restrictScalars,
    fixedFieldGroupEquiv_restrictScalars]
  exact MulAut.conjNormal_apply g h

/-- The subgroup character expressed on the actual Galois group over
the fixed field. -/
def fixedFieldCharacter (eta : H →* ℂˣ) :
    (L ≃ₐ[fixedField F L H] L) →* ℂˣ :=
  eta.comp (fixedFieldGroupEquiv F L H).symm.toMonoidHom

omit [H.Normal] in
theorem fixedFieldCharacter_cube (eta : H →* ℂˣ)
    (heta : ∀ h : H, eta h ^ 3 = 1)
    (h : L ≃ₐ[fixedField F L H] L) :
    fixedFieldCharacter F L H eta h ^ 3 = 1 :=
  heta ((fixedFieldGroupEquiv F L H).symm h)

/-- The actual subgroup conjugation law transports to character inversion
on the fixed-field Galois group. -/
theorem fixedFieldCharacter_conjugation (eta : H →* ℂˣ) (g : L ≃ₐ[F] L)
    (hconj : ∀ h h' : H,
      (h' : L ≃ₐ[F] L) = g * (h : L ≃ₐ[F] L) * g⁻¹ → eta h' = (eta h)⁻¹) :
    (fixedFieldCharacter F L H eta).comp (fixedFieldConjugation F L H g) =
      (fixedFieldCharacter F L H eta)⁻¹ := by
  apply MonoidHom.ext
  intro h
  change eta ((fixedFieldGroupEquiv F L H).symm
    ((fixedFieldGroupEquiv F L H)
      (MulAut.conjNormal g ((fixedFieldGroupEquiv F L H).symm h)))) =
        (eta ((fixedFieldGroupEquiv F L H).symm h))⁻¹
  rw [MulEquiv.symm_apply_apply]
  exact hconj _ _ (MulAut.conjNormal_apply _ _)

variable [IsGalois F L]

omit [FiniteDimensional F L] in
/-- The actual top-field automorphism and its restriction commute with
the actual fixed-field embedding. -/
theorem fixedFieldAutomorphism_commutes (g : L ≃ₐ[F] L)
    (x : fixedField F L H) :
    g (algebraMap (fixedField F L H) L x) =
      algebraMap (fixedField F L H) L (fixedFieldAutomorphism F L H g x) :=
  (AlgEquiv.restrictNormal_commutes g (fixedField F L H) x).symm

omit [FiniteDimensional F L] in
/-- Base-field units are fixed by the actual restricted automorphism. -/
theorem fixedFieldAutomorphism_map_base_unit (g : L ≃ₐ[F] L) (u : Fˣ) :
    Units.map (fixedFieldAutomorphism F L H g).toMonoidHom
        (Units.map (algebraMap F (fixedField F L H)).toMonoidHom u) =
      Units.map (algebraMap F (fixedField F L H)).toMonoidHom u := by
  apply Units.ext
  exact (fixedFieldAutomorphism F L H g).commutes (u : F)

section Reciprocity

open LanglandsFirstMainLemma ClassicalArtinLocalConstants ClassicalFiniteReciprocity

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension F L]

/-- Actual reciprocity pullback of the transported cubic character is
trivial on the embedded base-field units. Naturality supplies inversion,
while the cubic-order property excludes the remaining quadratic value. -/
theorem reciprocityCharacter_trivial_on_base
    (eta : H →* ℂˣ) (heta : ∀ h : H, eta h ^ 3 = 1)
    (g : L ≃ₐ[F] L)
    (hconj : ∀ h h' : H,
      (h' : L ≃ₐ[F] L) = g * (h : L ≃ₐ[F] L) * g⁻¹ → eta h' = (eta h)⁻¹) :
    letI := fixedFieldValuativeRel F L H
    letI := fixedFieldTopology F L H
    letI := (fixedField_localField F L H).1
    ∀ u : Fˣ,
      reciprocityCharacter (fixedField F L H) L (fixedFieldCharacter F L H eta)
        (Units.map (algebraMap F (fixedField F L H)).toMonoidHom u) = 1 := by
  letI := fixedFieldValuativeRel F L H
  letI := fixedFieldTopology F L H
  letI := (fixedField_localField F L H).1
  letI : ValuativeExtension F (fixedField F L H) := (fixedField_localField F L H).2.1
  intro u
  let v := Units.map (algebraMap F (fixedField F L H)).toMonoidHom u
  have hn := reciprocityCharacter_conjugation F (fixedField F L H) L
    g (fixedFieldAutomorphism F L H g) (fixedFieldConjugation F L H g)
    (fixedFieldAutomorphism_commutes F L H g)
    (fixedFieldConjugation_restrictScalars F L H g)
    (fixedFieldCharacter F L H eta) v
  rw [fixedFieldAutomorphism_map_base_unit,
    fixedFieldCharacter_conjugation F L H eta g hconj] at hn
  rw [map_inv (reciprocityCharacter (fixedField F L H) L)
    (fixedFieldCharacter F L H eta)] at hn
  change reciprocityCharacter (fixedField F L H) L (fixedFieldCharacter F L H eta) v =
    (reciprocityCharacter (fixedField F L H) L (fixedFieldCharacter F L H eta) v)⁻¹ at hn
  have hetaPow : fixedFieldCharacter F L H eta ^ 3 = 1 := by
    apply MonoidHom.ext
    intro h
    exact fixedFieldCharacter_cube F L H eta heta h
  have hrecPow :
      reciprocityCharacter (fixedField F L H) L (fixedFieldCharacter F L H eta) ^ 3 = 1 := by
    rw [← map_pow, hetaPow, map_one]
  have hcube := DFunLike.congr_fun hrecPow v
  let z := reciprocityCharacter (fixedField F L H) L (fixedFieldCharacter F L H eta) v
  have hsq : z ^ 2 = 1 := by
    calc
      z ^ 2 = z * z := pow_two z
      _ = z⁻¹ * z := congrArg (fun t => t * z) hn
      _ = 1 := inv_mul_cancel z
  have hcube' : z ^ 3 = 1 := by simpa [z] using hcube
  rw [pow_succ, hsq, one_mul] at hcube'
  exact hcube'

end Reciprocity

end

end GL3LLC.CubicFixedFieldConjugation
