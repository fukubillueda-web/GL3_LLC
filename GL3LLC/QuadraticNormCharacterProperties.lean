import GL3LLC.ClassicalQuadraticNormCharacter

/-!
# Uniqueness and square-factor invariance of the quadratic norm character

The character is determined by its quadratic order and actual conic norm
equation. Scaling the second conic coordinate proves invariance under a
nonzero square factor in the first parameter. No additional classical input
is used.
-/

namespace GL3LLC.QuadraticNormCharacterProperties

open LanglandsFirstMainLemma ClassicalQuadraticNormCharacter

/-- Multiplication of the radicand by a nonzero square preserves its norm
equation, by scaling the second coordinate. -/
theorem norm_conic_mul_sq_iff
    {F : Type*} [Field F] (a b s : F) (hs : s ≠ 0) :
    (∃ x y : F, b = x ^ 2 - (a * s ^ 2) * y ^ 2) ↔
      ∃ x y : F, b = x ^ 2 - a * y ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨x, s * y, ?_⟩
    rw [h]
    ring
  · rintro ⟨x, y, h⟩
    refine ⟨x, y / s, ?_⟩
    rw [h]
    field_simp [hs]

section LocalFields

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- Two quadratic complex-valued characters with the same kernel coincide. -/
theorem quadraticCharacters_ext_of_eq_one_iff
    (chi₁ chi₂ : ContinuousQuasiChar F)
    (hsq₁ : ∀ b : Fˣ, chi₁ b ^ 2 = 1)
    (hsq₂ : ∀ b : Fˣ, chi₂ b ^ 2 = 1)
    (hker : ∀ b : Fˣ, chi₁ b = 1 ↔ chi₂ b = 1) :
    chi₁ = chi₂ := by
  ext b
  by_cases h : chi₁ b = 1
  · rw [h, (hker b).mp h]
  have h₂ : chi₂ b ≠ 1 := fun hb => h ((hker b).mpr hb)
  have hsign₁ : chi₁ b = 1 ∨ chi₁ b = -1 :=
    Units.sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [one_pow] using hsq₁ b)
  have hsign₂ : chi₂ b = 1 ∨ chi₂ b = -1 :=
    Units.sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [one_pow] using hsq₂ b)
  rw [hsign₁.resolve_left h, hsign₂.resolve_left h₂]

/-- The order-two and norm-equation conditions alone characterize the
chosen quadratic norm character; the tame formula is not needed. -/
theorem quadraticNormCharacter_unique_of_sq_and_norm
    (hchar : ringChar (ResidueField F) ≠ 2) (a : Fˣ)
    (chi : ContinuousQuasiChar F)
    (hsq : ∀ b : Fˣ, chi b ^ 2 = 1)
    (hnorm : ∀ b : Fˣ, chi b = 1 ↔
      ∃ x y : F, (b : F) = x ^ 2 - (a : F) * y ^ 2) :
    chi = quadraticNormCharacter F hchar a := by
  apply quadraticCharacters_ext_of_eq_one_iff F chi
    (quadraticNormCharacter F hchar a) hsq (quadraticNormCharacter_sq F hchar a)
  intro b
  exact (hnorm b).trans (quadraticNormCharacter_norm_iff F hchar a b).symm

/-- Uniqueness for the full classical specification. -/
theorem quadraticNormCharacter_unique
    (hchar : ringChar (ResidueField F) ≠ 2) (a : Fˣ)
    (chi : ContinuousQuasiChar F) (hchi : IsQuadraticNormCharacter F a chi) :
    chi = quadraticNormCharacter F hchar a :=
  quadraticNormCharacter_unique_of_sq_and_norm F hchar a chi hchi.1 hchi.2.1

/-- A nonzero square factor in the first parameter does not change the
actual quadratic norm character. -/
theorem quadraticNormCharacter_mul_sq
    (hchar : ringChar (ResidueField F) ≠ 2) (a s : Fˣ) :
    quadraticNormCharacter F hchar (a * s ^ 2) =
      quadraticNormCharacter F hchar a := by
  apply quadraticNormCharacter_unique_of_sq_and_norm F hchar a
    (quadraticNormCharacter F hchar (a * s ^ 2))
    (quadraticNormCharacter_sq F hchar (a * s ^ 2))
  intro b
  rw [quadraticNormCharacter_norm_iff]
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using
    norm_conic_mul_sq_iff (a : F) (b : F) (s : F) s.ne_zero

/-- Field-level square-factor equality, suitable for an actual
discriminant identity whose square witness is initially a field element. -/
theorem quadraticNormCharacter_eq_of_mul_sq
    (hchar : ringChar (ResidueField F) ≠ 2) (a a' : Fˣ)
    (s : F) (hs : s ≠ 0) (ha : (a' : F) = (a : F) * s ^ 2) :
    quadraticNormCharacter F hchar a' = quadraticNormCharacter F hchar a := by
  have hau : a' = a * (Units.mk0 s hs) ^ 2 := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using ha
  rw [hau, quadraticNormCharacter_mul_sq]

end LocalFields

end GL3LLC.QuadraticNormCharacterProperties
