import GL3LLC.StrictLaurentStability
import GL3LLC.StrictPrincipalValue

/-!
# Stability of the correction character on principal digits

For `lem:strict-kappa-stability`, only the indices with
`3i ≤ 3w - m - j` in the two finite jets affect a principal digit of
depth at least `j`. The numerator jet has exponents divisible by three,
whereas the denominator jet is cubed in the correction formula.
Transporting the two coefficient models to a common field lets the
same calculation compare principal digits from distinct extensions.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.StrictJetStability

open CorrectionCharacter StrictLaurentStability StrictCubicKappa
open StrictKappaTransportCompatibility StationaryFieldFormalEvaluation
open StationarySharedCoefficientModel

variable {k K L : Type*} [Field k] [Field K] [Field L]

/-- The cutoff on numerator indices gives agreement through exponent
`n` after dilation. -/
theorem dilated_close (n : ℤ) (R : ℕ) (W W' : Fin (R + 1) → k)
    (he : ∀ i : Fin (R + 1), 3 * (i.val : ℤ) ≤ n → W i = W' i) :
    let x := dilatedFiniteJet R W - dilatedFiniteJet R W'
    x = 0 ∨ n < x.order := by
  dsimp only
  rw [zero_or_order_gt_iff]
  intro j hj
  rw [coeff_sub, sub_eq_zero, dilatedFiniteJet, dilatedFiniteJet, coeff_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_single, coeff_single]
  split
  · exact he i (by omega)
  · rfl

/-- Shifting the denominator by `w` changes its absolute order, leaving
the relative cutoff on its coefficients unchanged. -/
theorem shifted_close (n w : ℤ) (R : ℕ) (D D' : Fin (R + 1) → k)
    (he : ∀ i : Fin (R + 1), 3 * (i.val : ℤ) ≤ n → D i = D' i) :
    let x := shiftedFiniteJet w R D - shiftedFiniteJet w R D'
    x = 0 ∨ n < 3 * (x.order - w) := by
  let x := shiftedFiniteJet w R D - shiftedFiniteJet w R D'
  change x = 0 ∨ _
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  by_contra! hle
  apply coeff_order_eq_zero.not.mpr hx
  generalize hj : x.order = j
  change 3 * (x.order - w) ≤ n at hle
  rw [hj] at hle
  unfold x
  rw [coeff_sub, sub_eq_zero, shiftedFiniteJet, shiftedFiniteJet,
    coeff_single_mul, coeff_single_mul, one_mul, one_mul, finiteJet, finiteJet, coeff_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_single, coeff_single]
  split
  · exact he i (by omega)
  · rfl

private theorem shifted_ne_zero (w : ℤ) (R : ℕ) (D : Fin (R + 1) → k) (hD : D 0 ≠ 0) :
    shiftedFiniteJet w R D ≠ 0 := by
  apply mul_ne_zero (single_ne_zero one_ne_zero)
  apply ne_zero_of_coeff_ne_zero (g := (0 : ℤ))
  rw [finiteJet_coeff_zero]
  exact hD

private theorem principal_depth (j t : ℤ) (ht : j ≤ t) (z : k) :
    principalUnit t z = 1 ∨ j ≤ (principalUnit t z - 1).order := by
  by_cases hz : z = 0
  · left
    simp [principalUnit, hz]
  · right
    rw [principalUnit, add_sub_cancel_left, order_single hz]
    exact ht

/-- In a single coefficient field, equality on the truncated jets gives
the same correction at every principal digit of sufficient depth. -/
theorem principal_eq_same [CharP k 3] (Ψ : AddChar k ℂˣ)
    (m w j : ℤ) (hj : 0 < j) (R : ℕ) (a : k)
    (W W' D D' : Fin (R + 1) → k)
    (hW : W 0 ≠ 0) (hW' : W' 0 ≠ 0) (hD : D 0 ≠ 0) (hD' : D' 0 ≠ 0)
    (hWjet : ∀ i : Fin (R + 1), 3 * (i.val : ℤ) ≤ 3 * w - m - j → W i = W' i)
    (hDjet : ∀ i : Fin (R + 1), 3 * (i.val : ℤ) ≤ 3 * w - m - j → D i = D' i)
    (z : k) (t : ℕ) (ht : j ≤ (t : ℤ)) :
    correctionValue Ψ (actualNegativeCorrectionCoefficient m a
      (dilatedFiniteJet R W) (shiftedFiniteJet w R D)) (principalUnit (t : ℤ) z) =
      correctionValue Ψ (actualNegativeCorrectionCoefficient m a
        (dilatedFiniteJet R W') (shiftedFiniteJet w R D')) (principalUnit (t : ℤ) z) :=
  correctionValue_stable Ψ m w j hj a _ _ _ _
    (dilatedFiniteJet_order_zero R W hW) (dilatedFiniteJet_order_zero R W' hW')
    (shifted_ne_zero w R D hD) (shifted_ne_zero w R D' hD')
    (shiftedFiniteJet_order w R D hD) (shiftedFiniteJet_order w R D' hD')
    (dilated_close _ R W W' hWjet) (shifted_close _ w R D D' hDjet)
    _ (principal_depth j t ht z)

theorem transport_dilated (r : k ≃+* K) (R : ℕ) (W : Fin (R + 1) → k) :
    residueLaurentTransport r (dilatedFiniteJet R W) = dilatedFiniteJet R (r ∘ W) := by
  simp only [dilatedFiniteJet, map_sum, residueLaurentTransport_single, Function.comp_apply]

theorem transport_shifted (r : k ≃+* K) (w : ℤ) (R : ℕ) (D : Fin (R + 1) → k) :
    residueLaurentTransport r (shiftedFiniteJet w R D) = shiftedFiniteJet w R (r ∘ D) := by
  simp only [shiftedFiniteJet, finiteJet, map_mul, map_sum, residueLaurentTransport_single,
    map_one, Function.comp_apply]

private theorem transport_trunc (r : k ≃+* K) (x : k⸨X⸩) :
    residueLaurentTransport r (HahnSeries.truncLT 0 x) =
      HahnSeries.truncLT 0 (residueLaurentTransport r x) := by
  apply HahnSeries.ext
  funext i
  change r ((HahnSeries.truncLT 0 x).coeff i) = _
  rw [HahnSeries.coeff_truncLT, HahnSeries.coeff_truncLT]
  split
  · rfl
  · exact map_zero r

/-- The finite negative part of the correction coefficient commutes
with change of the residue field. -/
theorem transport_coefficient (r : k ≃+* K) (m : ℤ) (a : k) (W D : k⸨X⸩) :
    residueLaurentTransport r (actualNegativeCorrectionCoefficient m a W D) =
    actualNegativeCorrectionCoefficient m (r a) (residueLaurentTransport r W)
      (residueLaurentTransport r D) := by
  simp only [actualNegativeCorrectionCoefficient, transport_trunc,
    actualCorrectionCoefficient, map_div₀, map_mul, map_pow, residueLaurentTransport_single,
    map_intCast, map_inv₀]

/-- With corresponding residue characters, the jet comparison at
indices `3i ≤ 3w - m - j` suffices to compare the correction characters
of the two fields on all principal digits at depth at least `j`. -/
theorem principal_eq [CharP L 3] (r : k ≃+* K) (s : k ≃+* L)
    (Ψ : AddChar K ℂˣ) (Ψ' : AddChar L ℂˣ) (hΨ : ∀ z : k, Ψ (r z) = Ψ' (s z))
    (m w j : ℤ) (hj : 0 < j) (R : ℕ) (a : k)
    (W W' : Fin (R + 1) → k) (D : Fin (R + 1) → K) (D' : Fin (R + 1) → L)
    (hW : W 0 ≠ 0) (hW' : W' 0 ≠ 0) (hD : D 0 ≠ 0) (hD' : D' 0 ≠ 0)
    (hWjet : ∀ i : Fin (R + 1), 3 * (i.val : ℤ) ≤ 3 * w - m - j → W i = W' i)
    (hDjet : ∀ i : Fin (R + 1), 3 * (i.val : ℤ) ≤ 3 * w - m - j →
      r.symm (D i) = s.symm (D' i))
    (z : k) (t : ℕ) (ht : j ≤ (t : ℤ)) :
    correctionValue Ψ (actualNegativeCorrectionCoefficient m (r a)
      (residueLaurentTransport r (dilateLaurentThree (finiteJet R W)))
      (shiftedFiniteJet w R D)) (principalUnit (t : ℤ) (r z)) =
    correctionValue Ψ' (actualNegativeCorrectionCoefficient m (s a)
      (residueLaurentTransport s (dilateLaurentThree (finiteJet R W')))
      (shiftedFiniteJet w R D')) (principalUnit (t : ℤ) (s z)) := by
  let u := r.symm.trans s
  have hu (x : k) : u (r x) = s x := by simp [u]
  have hΨu (x : K) : Ψ' (u x) = Ψ x := by
    simpa [u] using (hΨ (r.symm x)).symm
  have ht0 : 0 < t := by omega
  have hWmap : u ∘ (r ∘ W) = s ∘ W := funext fun i => hu (W i)
  have hdmap (i : Fin (R + 1)) (hi : 3 * (i.val : ℤ) ≤ 3 * w - m - j) :
      (u ∘ D) i = D' i := by
    change s (r.symm (D i)) = D' i
    rw [hDjet i hi, s.apply_symm_apply]
  rw [← correctionValue_principal_transport u Ψ' Ψ hΨu _ t ht0 (r z), hu,
    transport_coefficient, hu, transport_shifted,
    dilateLaurentThree_finiteJet, dilateLaurentThree_finiteJet, transport_dilated r,
    transport_dilated u, transport_dilated s, hWmap]
  exact principal_eq_same Ψ' m w j hj R (s a) (s ∘ W) (s ∘ W') (u ∘ D) D'
    ((map_ne_zero_iff s s.injective).mpr hW) ((map_ne_zero_iff s s.injective).mpr hW')
    ((map_ne_zero_iff u u.injective).mpr hD) hD'
    (fun i hi => congrArg s (hWjet i hi)) hdmap (s z) t ht

end GL3LLC.StrictJetStability
