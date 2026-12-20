import GL3LLC.StationaryBaseExpansionOrder

/-!
# One coefficient model for the base and extension calculations

The finite base polynomial is retained throughout: its shifted Laurent jet
realizes the actual base coefficient to the stationary depth, and its
transported cubic dilation is exactly the Laurent polynomial used to choose
the formal cube root in the actual denominator.
-/

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationarySharedCoefficientModel

open GL3LLC.LocalCorrectionCharacter
open GL3LLC.CorrectionCharacter
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryBaseExpansionOrder
open GL3LLC.StrictKappaTransportCompatibility

/-- The selected realization of the shifted polynomial jet is the same
prefix of the original base-field Teichmuller polynomial. -/
theorem selectedCFieldAtRadius_shifted_polynomial_eq_prefix
    (F : Type*) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (d j R : ℕ) (hR : d - j ≤ R)
    (rho : ringOfIntegers F) (p : Polynomial (ResidueField F)) :
    selectedCFieldAtRadius F d j R rho
        (shiftedFiniteJet (-(d : ℤ)) R (fun i => p.coeff i.val)) =
      (ringPolynomialOfPolynomial F (d - j + 1) rho p : F) / (rho : F) ^ d := by
  let N : ℕ := d - j + 1
  let a : Fin (R + 1) → ResidueField F := fun i => p.coeff i.val
  let c0 : (ResidueField F)⸨X⸩ := shiftedFiniteJet (-(d : ℤ)) R a
  have hNL : N ≤ R + 1 := by dsimp [N]; omega
  have hscaled :
      PowerSeries.trunc N (scaledLaurentPowerSeries d c0) =
        PowerSeries.trunc N (p : PowerSeries (ResidueField F)) := by
    ext n
    simp only [PowerSeries.coeff_trunc]
    by_cases hn : n < N
    · rw [if_pos hn, if_pos hn]
      have hnR : n < R + 1 := lt_of_lt_of_le hn hNL
      rw [scaledLaurentPowerSeries_shiftedFiniteJet_coeff d R n hnR a]
      simp [a]
    · rw [if_neg hn, if_neg hn]
  change selectedCFieldAtRadius F d j R rho c0 = _
  simp only [selectedCFieldAtRadius]
  change
    (ringPolynomialOfPolynomial F (R + 1) rho
        (PowerSeries.trunc N (scaledLaurentPowerSeries d c0)) : F) /
        (rho : F) ^ d = _
  rw [hscaled, ringPolynomialOfPolynomial_trunc_eq_prefix F N (R + 1) hNL]

/-- A finite base-field approximation gives the stationary remainder for
the selected realization of that same polynomial's Laurent jet. -/
theorem selectedCFieldAtRadius_remainder_of_cform_remainder
    (F : Type*) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (d j R : ℕ) (hjd : j ≤ d) (hR : d - j ≤ R)
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (p : Polynomial (ResidueField F))
    (hrem : c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
        (rho : F) ^ d ∈ lattice F (((R + 1 : ℕ) : ℤ) - (d : ℤ))) :
    c - selectedCFieldAtRadius F d j R rho
        (shiftedFiniteJet (-(d : ℤ)) R (fun i => p.coeff i.val)) ∈
      lattice F (1 - (j : ℤ)) := by
  rw [selectedCFieldAtRadius_shifted_polynomial_eq_prefix F d j R hR rho p]
  have hfull : c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
      (rho : F) ^ d ∈ lattice F (1 - (j : ℤ)) :=
    lattice_antitone F (by omega) hrem
  have hprefix := stationary_scaled_ringPolynomial_prefix_remainder_mem
    F (d - j + 1) (R + 1) d (by omega) rho hrho p
  have hdepth : ((d - j + 1 : ℕ) : ℤ) - (d : ℤ) = 1 - (j : ℤ) := by omega
  rw [hdepth] at hprefix
  simpa only [sub_add_sub_cancel] using add_mem_lattice F hfull hprefix

/-- Coefficientwise residue transport takes a Laurent monomial to the
monomial with the transported coefficient. -/
theorem residueLaurentTransport_single
    {k k' : Type*} [Field k] [Field k']
    (r : k' ≃+* k) (n : ℤ) (a : k') :
    residueLaurentTransport r (HahnSeries.single n a) =
      HahnSeries.single n (r a) := by
  apply HahnSeries.ext
  funext i
  change r ((HahnSeries.single n a).coeff i) =
    (HahnSeries.single n (r a)).coeff i
  by_cases hi : i = n <;> simp [hi]

/-- Transporting the cubic dilation of the shifted jet produces precisely
the finite Laurent polynomial used for the denominator cube root. -/
theorem residueLaurentTransport_dilate_shiftedFiniteJet
    {k k' : Type*} [Field k] [Field k']
    (r : k' ≃+* k) (d R : ℕ) (a : Fin (R + 1) → k') :
    residueLaurentTransport r
        (dilateLaurentThree (shiftedFiniteJet (-(d : ℤ)) R a)) =
      ∑ i : Fin (R + 1),
        HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (r (a i)) := by
  classical
  rw [dilateLaurentThree_shiftedFiniteJet, map_mul,
    residueLaurentTransport_single, dilatedFiniteJet, map_sum, Finset.mul_sum]
  simp only [map_one]
  apply Finset.sum_congr rfl
  intro i hi
  rw [residueLaurentTransport_single, HahnSeries.single_mul_single, one_mul]
  apply congrArg (fun n : ℤ => HahnSeries.single n (r (a i)))
  omega

/-- All three properties for a single, specified coefficient model.  Both
the selected base-field realization and the transported cube polynomial
are attached to the given polynomial `p`. -/
theorem shared_coefficient_model_of_cform_remainder
    (F : Type*) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {k : Type*} [Field k] (r : ResidueField F ≃+* k)
    (d j R : ℕ) (hjd : j ≤ d) (hR : d - j ≤ R)
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (p : Polynomial (ResidueField F)) (hp0 : p.coeff 0 ≠ 0)
    (hrem : c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
        (rho : F) ^ d ∈ lattice F (((R + 1 : ℕ) : ℤ) - (d : ℤ))) :
    let c0 : (ResidueField F)⸨X⸩ :=
      shiftedFiniteJet (-(d : ℤ)) R (fun i => p.coeff i.val)
    c0.order = -(d : ℤ) ∧
      c - selectedCFieldAtRadius F d j R rho c0 ∈ lattice F (1 - (j : ℤ)) ∧
      residueLaurentTransport r (dilateLaurentThree c0) =
        ∑ i : Fin (R + 1),
          HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (r (p.coeff i.val)) := by
  dsimp only
  refine ⟨?_, selectedCFieldAtRadius_remainder_of_cform_remainder
    F d j R hjd hR rho hrho c p hrem, ?_⟩
  · exact shiftedFiniteJet_order (-(d : ℤ)) R (fun i => p.coeff i.val) hp0
  · exact residueLaurentTransport_dilate_shiftedFiniteJet r d R (fun i => p.coeff i.val)

/-- The same package derives the leading nonvanishing condition from the
actual order and remainder, rather than asking for it separately. -/
theorem shared_coefficient_model_of_actual_order
    (F : Type*) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {k : Type*} [Field k] (r : ResidueField F ≃+* k)
    (d j R : ℕ) (hjd : j ≤ d) (hR : d - j ≤ R)
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (p : Polynomial (ResidueField F))
    (hrem : c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
        (rho : F) ^ d ∈ lattice F (((R + 1 : ℕ) : ℤ) - (d : ℤ))) :
    let c0 : (ResidueField F)⸨X⸩ :=
      shiftedFiniteJet (-(d : ℤ)) R (fun i => p.coeff i.val)
    c0.order = -(d : ℤ) ∧
      c - selectedCFieldAtRadius F d j R rho c0 ∈ lattice F (1 - (j : ℤ)) ∧
      residueLaurentTransport r (dilateLaurentThree c0) =
        ∑ i : Fin (R + 1),
          HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (r (p.coeff i.val)) := by
  exact shared_coefficient_model_of_cform_remainder F r d j R hjd hR rho hrho c p
    (cform_coordinate_coeff_zero_ne_zero F R d rho hrho c hc p hrem) hrem

end GL3LLC.StationarySharedCoefficientModel
