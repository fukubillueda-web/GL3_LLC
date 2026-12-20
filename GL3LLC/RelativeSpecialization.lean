import GL3LLC.FourierRelativeBasis
import GL3LLC.FourierEvaluation

/-!
# Specializing a punctured formal disk

Coefficient specialization extends across the inversion of the
parameter. A relative parameter of the form X^N times a unit has
order N in every fiber, and substitution commutes with specialization.
-/

open scoped PowerSeries LaurentSeries

namespace GL3LLC.Fourier.RelativeBasis

open HahnSeries LaurentEmbedding

noncomputable section

variable {R K : Type} [CommRing R] [Field K] (y : R →+* K)

private theorem map_X_unit :
    IsUnit (((ofPowerSeries ℤ K).comp (PowerSeries.map y)) PowerSeries.X) := by
  rw [RingHom.comp_apply, PowerSeries.map_X, ofPowerSeries_X]
  exact isUnit_iff_ne_zero.mpr (single_ne_zero one_ne_zero)

/-- Specialize the coefficients, sending the invertible source parameter
to the usual Laurent parameter. -/
def specialize : Localization.Away (PowerSeries.X : R⟦X⟧) →+* K⸨X⸩ :=
  IsLocalization.Away.lift PowerSeries.X (map_X_unit y)

@[simp] theorem specialize_apply (p : R⟦X⟧) :
    specialize y (algebraMap R⟦X⟧ (Localization.Away (PowerSeries.X : R⟦X⟧)) p) =
      (PowerSeries.map y p : K⸨X⸩) :=
  IsLocalization.Away.lift_eq PowerSeries.X (map_X_unit y) p

theorem specialize_X :
    specialize y (algebraMap R⟦X⟧ (Localization.Away (PowerSeries.X : R⟦X⟧)) PowerSeries.X) =
      (parameterUnit K : K⸨X⸩) := by
  rw [specialize_apply, PowerSeries.map_X, ofPowerSeries_X]
  rfl

private theorem coe_unit_order (p : K⟦X⟧) (hp : IsUnit p) :
    (p : K⸨X⸩).order = 0 := by
  have hc := (PowerSeries.isUnit_iff_constantCoeff.mp hp).ne_zero
  apply le_antisymm
  · apply order_le_of_coeff_ne_zero
    simpa only [PowerSeries.coeff_coe, if_neg (lt_irrefl _), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  by_contra! h
  have hz := coeff_order_eq_zero.mp
    (show (p : K⸨X⸩).coeff (p : K⸨X⸩).order = 0 by rw [PowerSeries.coeff_coe, if_pos h])
  exact (hp.map (ofPowerSeries ℤ K)).ne_zero hz

variable (N : ℕ) (hN : 0 < N) (u : R⟦X⟧) (hu : IsUnit u)

include hu in
theorem specialize_ne_zero :
    (PowerSeries.map y (PowerSeries.X ^ N * u) : K⸨X⸩) ≠ 0 := by
  rw [map_mul, map_pow, PowerSeries.map_X, map_mul, map_pow, ofPowerSeries_X]
  exact mul_ne_zero (pow_ne_zero _ (single_ne_zero one_ne_zero))
    ((hu.map (PowerSeries.map y)).map (ofPowerSeries ℤ K)).ne_zero

include hu in
theorem specialize_order :
    (PowerSeries.map y (PowerSeries.X ^ N * u) : K⸨X⸩).order = (N : ℤ) := by
  have h := hu.map (PowerSeries.map y)
  rw [map_mul, map_pow, PowerSeries.map_X, map_mul, map_pow, ofPowerSeries_X,
    order_mul (pow_ne_zero _ (single_ne_zero one_ne_zero)) (h.map (ofPowerSeries ℤ K)).ne_zero,
    order_pow, order_single one_ne_zero, coe_unit_order _ h, add_zero, nsmul_eq_mul, mul_one]

include hN hu in
theorem specialize_pos :
    0 < (PowerSeries.map y (PowerSeries.X ^ N * u) : K⸨X⸩).order := by
  rw [specialize_order y N u hu]
  exact_mod_cast hN

/-- The specialization of any localization map induced by the given
substitution agrees with substitution of the specialized Laurent parameter. -/
theorem specialize_subst
    (φ : Localization.Away (PowerSeries.X : R⟦X⟧) →+*
      Localization.Away (PowerSeries.X : R⟦X⟧))
    (hφ : ∀ p : R⟦X⟧, φ (algebraMap R⟦X⟧ _ p) =
      algebraMap R⟦X⟧ _ (PowerSeries.subst (PowerSeries.X ^ N * u) p))
    (x : Localization.Away (PowerSeries.X : R⟦X⟧)) :
    specialize y (φ x) =
      embed _ (specialize_pos y N hN u hu) (specialize y x) := by
  let T := (PowerSeries.map y (PowerSeries.X ^ N * u) : K⸨X⸩)
  have hT : 0 < T.order := specialize_pos y N hN u hu
  have he : LaurentSupport.nonnegativePart T = PowerSeries.map y (PowerSeries.X ^ N * u) := by
    apply ofPowerSeries_injective (Γ := ℤ)
    exact integral_parameter T hT
  have hc : (specialize y).comp φ = (embed T hT).toRingHom.comp (specialize y) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧))
    apply RingHom.ext
    intro p
    change specialize y (φ (algebraMap R⟦X⟧ _ p)) =
      embed T hT (specialize y (algebraMap R⟦X⟧ _ p))
    rw [hφ, specialize_apply, specialize_apply, embed_powerSeries, he]
    exact congrArg (ofPowerSeries ℤ K) (PowerSeries.map_subst (h := y) (hasSubst N hN u) p)
  exact DFunLike.congr_fun hc x

end

end GL3LLC.Fourier.RelativeBasis
