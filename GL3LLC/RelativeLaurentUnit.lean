import GL3LLC.RelativeTransfer

/-!
# A uniform Laurent expansion for relative units

Over a domain, the order of an invertible function on the punctured formal
disk is constant after every specialization to a field. Its unit part is the
specialization of a single invertible power series.
-/

open LanglandsFirstMainLemma
open scoped PowerSeries LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.RelativeBasis

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R]

/-- The invertible coordinate on the punctured disk. -/
def diskParameter (R : Type) [CommRing R] : (Punctured R)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := Punctured R) (PowerSeries.X : R⟦X⟧)).unit

@[simp] theorem diskParameter_val (R : Type) [CommRing R] :
    (diskParameter R : Punctured R) = algebraMap R⟦X⟧ (Punctured R) PowerSeries.X := rfl

/-- Clearing the denominators of a unit and its inverse gives two power
series whose product is a power of X. Primality of X then gives a single
signed order and an invertible numerator. -/
theorem exists_power_mul_unit (g : (Punctured R)ˣ) :
    ∃ (j : ℤ) (u : R⟦X⟧), IsUnit u ∧
      (g : Punctured R) = (↑(diskParameter R ^ j) : Punctured R) *
        algebraMap R⟦X⟧ (Punctured R) u := by
  let r := algebraMap R⟦X⟧ (Punctured R)
  obtain ⟨m, p, hp⟩ := IsLocalization.Away.surj (PowerSeries.X : R⟦X⟧) (g : Punctured R)
  obtain ⟨n, q, hq⟩ := IsLocalization.Away.surj (PowerSeries.X : R⟦X⟧) (↑g⁻¹ : Punctured R)
  have he : p * q = PowerSeries.X ^ (m+n) := by
    apply IsLocalization.injective (Punctured R)
      (powers_le_nonZeroDivisors_of_noZeroDivisors PowerSeries.X_ne_zero)
    rw [map_mul, ← hp, ← hq, mul_mul_mul_comm, Units.mul_inv, one_mul, ← pow_add, map_pow]
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow PowerSeries.X_prime (m+n)).mp
    (show p ∣ PowerSeries.X ^ (m+n) from ⟨q, he.symm⟩)
  obtain ⟨u, hu⟩ := hi.symm
  refine ⟨(i : ℤ) - m, (u : R⟦X⟧), u.isUnit, ?_⟩
  apply (IsLocalization.Away.algebraMap_isUnit (S := Punctured R)
    (PowerSeries.X : R⟦X⟧)).pow m |>.mul_right_cancel
  rw [hp, ← hu, map_mul, map_pow]
  have hpow : (↑(diskParameter R ^ ((i : ℤ) - m)) : Punctured R) *
      r PowerSeries.X ^ m = r PowerSeries.X ^ i := by
    change _ * (diskParameter R : Punctured R) ^ m = (diskParameter R : Punctured R) ^ i
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      sub_add_cancel, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [mul_right_comm (↑(diskParameter R ^ ((i : ℤ) - m)) : Punctured R), hpow]

variable {K : Type} [Field K] (y : R →+* K)

omit [IsDomain R] in
theorem specialize_diskParameter :
    Units.map (specialize y).toMonoidHom (diskParameter R) = parameterUnit K :=
  Units.ext (specialize_X y)

omit [IsDomain R] in
theorem specialize_power_mul_unit [Finite K] (g : (Punctured R)ˣ)
    (j : ℤ) (u : R⟦X⟧) (hu : IsUnit u)
    (hg : (g : Punctured R) = (↑(diskParameter R ^ j) : Punctured R) *
      algebraMap R⟦X⟧ (Punctured R) u) :
    let g' := Units.map (specialize y).toMonoidHom g
    unitOrder K⸨X⸩ g' = j ∧
      (Evaluation.unitPart g' : K⸨X⸩) = (PowerSeries.map y u : K⸨X⸩) := by
  let g' := Units.map (specialize y).toMonoidHom g
  have he : (g' : K⸨X⸩) = (parameterUnit K : K⸨X⸩) ^ j * (PowerSeries.map y u : K⸨X⸩) := by
    change specialize y (g : Punctured R) = _
    rw [hg, map_mul, specialize_apply]
    change (↑(Units.map (specialize y).toMonoidHom (diskParameter R ^ j)) : K⸨X⸩) * _ = _
    rw [map_zpow, specialize_diskParameter, Units.val_zpow_eq_zpow_val]
  have ho : unitOrder K⸨X⸩ g' = j := by
    have h0 : (PowerSeries.map y u : K⸨X⸩).order = 0 := by
      simpa only [pow_zero, one_mul, Nat.cast_zero] using specialize_order y 0 u hu
    have hn := ((hu.map (PowerSeries.map y)).map (HahnSeries.ofPowerSeries ℤ K)).ne_zero
    apply WithTop.coe_eq_coe.mp
    rw [← ord_coe_eq_unitOrder, he, ord_mul, WittPolar.ord_laurent hn, h0,
      WithTop.coe_zero, add_zero, ord_zpow, parameterUnit_ord]
    cases j with
    | ofNat d => simp
    | negSucc d => rw [negSucc_zsmul]; simp [Int.negSucc_eq]
  refine ⟨ho, ?_⟩
  change (Evaluation.unitPart g' : K⸨X⸩) = _
  rw [Evaluation.unitPart, ho, Units.val_div_eq_div_val, he, Units.val_zpow_eq_zpow_val,
    mul_div_cancel_left₀ _ (zpow_ne_zero _ (parameterUnit K).ne_zero)]

/-- Uniform unit data on all specializations to finite fields. -/
theorem exists_specialized_unit (g : (Punctured R)ˣ) :
    ∃ (j : ℤ) (u : R⟦X⟧), IsUnit u ∧
      (g : Punctured R) = (↑(diskParameter R ^ j) : Punctured R) *
        algebraMap R⟦X⟧ (Punctured R) u ∧
      ∀ (K : Type) [Field K] [Finite K] (y : R →+* K),
        let g' := Units.map (specialize y).toMonoidHom g
        unitOrder K⸨X⸩ g' = j ∧
          (Evaluation.unitPart g' : K⸨X⸩) = (PowerSeries.map y u : K⸨X⸩) := by
  obtain ⟨j, u, hu, hg⟩ := exists_power_mul_unit g
  exact ⟨j, u, hu, hg, fun _ _ _ y => specialize_power_mul_unit y g j u hu hg⟩

end

end GL3LLC.Fourier.RelativeBasis
