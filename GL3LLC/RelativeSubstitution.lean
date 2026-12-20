import GL3LLC.FourierRelativeBasis

/-!
# Substitution on the punctured formal disk

For a change of variable of order N with invertible leading coefficient and N
invertible in the coefficient ring, the induced map on the localization at X
is finite étale. The first N powers of X span over the substituted parameters.
-/

open scoped PowerSeries

namespace GL3LLC.Fourier.RelativeBasis

open PowerSeries

noncomputable section

abbrev Punctured (R : Type) [CommRing R] := Localization.Away (X : R⟦X⟧)

variable {R : Type} [CommRing R] (N : ℕ) (hN : 0 < N) (u : R⟦X⟧)
  (hu : IsUnit u) (hNu : IsUnit (N : R))

/-- The map of punctured disks obtained by substituting X^N u for X. -/
def substMap : Punctured R →+* Punctured R :=
  (exists_finite_etale N hN u hu hNu).choose

theorem substMap_apply (p : R⟦X⟧) :
    substMap N hN u hu hNu (algebraMap _ _ p) =
      algebraMap _ _ (subst (X ^ N * u) p : R⟦X⟧) :=
  (exists_finite_etale N hN u hu hNu).choose_spec.1 p

theorem substMap_X :
    substMap N hN u hu hNu (algebraMap R⟦X⟧ (Punctured R) X) =
      algebraMap R⟦X⟧ (Punctured R) (X ^ N * u) := by
  rw [substMap_apply, subst_X (hasSubst N hN u)]

theorem substMap_finite : (substMap N hN u hu hNu).Finite :=
  (exists_finite_etale N hN u hu hNu).choose_spec.2.1

theorem substMap_etale : (substMap N hN u hu hNu).Etale :=
  (exists_finite_etale N hN u hu hNu).choose_spec.2.2

include hN hu in
/-- Localizing at the new parameter gives the same punctured disk. -/
theorem punctured_away : IsLocalization.Away (X ^ N * u) (Punctured R) := by
  have h := away_parameter N hN u hu (Localization.Away (identify N hN u X))
  rw [Algebra.algebraMapSubmonoid_powers, structure_map, subst_X (hasSubst N hN u)] at h
  exact h

/-- Clear one common power of the new parameter, expand the numerator by
successive division, and absorb the denominator in each coefficient. -/
theorem substMap_span (a : Punctured R) :
    ∃ c : Fin N → Punctured R, a = ∑ i, substMap N hN u hu hNu (c i) *
        (algebraMap R⟦X⟧ (Punctured R) X) ^ i.val := by
  haveI := punctured_away N hN u hu
  obtain ⟨m, y, hy⟩ := IsLocalization.Away.surj (X ^ N * u) a
  let r := algebraMap R⟦X⟧ (Punctured R)
  let φ := substMap N hN u hu hNu
  let d : Punctured R := IsLocalization.Away.invSelf (X : R⟦X⟧) ^ m
  have hd : r (X ^ N * u) ^ m * φ d = 1 := by
    have hX : φ (r X) = r (X ^ N * u) := substMap_X N hN u hu hNu
    have hcancel : r X ^ m * d = 1 := by
      dsimp only [r, d]
      rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    rw [← hX, ← map_pow, ← map_mul, hcancel, map_one]
  obtain ⟨b, hb⟩ := (expansion_bijective N hN u hu).surjective y
  refine ⟨fun i => r (b i) * d, ?_⟩
  calc
    a = r y * φ d := by rw [← hy, mul_assoc, hd, mul_one]
    _ = _ := by
      rw [← hb, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      change r (X ^ i.val * subst (X ^ N * u) (b i)) * φ d =
        φ (r (b i) * d) * r X ^ i.val
      have hb' : φ (r (b i)) = r (subst (X ^ N * u) (b i)) :=
        substMap_apply N hN u hu hNu (b i)
      rw [map_mul, map_pow, map_mul, hb', mul_assoc, mul_comm]

end

end GL3LLC.Fourier.RelativeBasis
