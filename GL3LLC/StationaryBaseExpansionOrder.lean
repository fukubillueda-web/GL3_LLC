import GL3LLC.StationaryBaseCoefficientExpansion
import GL3LLC.StationaryActualModelEvaluation

/-!
# Leading order of the actual base coefficient expansion

The actual valuation of the base coefficient forces the first Teichmuller
digit of its finite approximation to be nonzero.  Consequently every cube
root of its cubic-spaced formal Laurent polynomial has the required order.
-/

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryBaseExpansionOrder

open GL3LLC.LocalCorrectionCharacter
open GL3LLC.CorrectionCharacter
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryActualCoefficientStability
open GL3LLC.StationaryBaseCoefficientExpansion

/-- The leading Teichmuller digit of an approximation through depth
`R + 1 - d` cannot vanish when the actual coefficient has order `-d`.
This isolates the argument used in `exists_selectedCFieldAtRadius_coordinate`. -/
theorem cform_coordinate_coeff_zero_ne_zero
    (F : Type*) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (R d : ℕ) (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (p : Polynomial (ResidueField F))
    (hrem : c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
        (rho : F) ^ d ∈ lattice F (((R + 1 : ℕ) : ℤ) - (d : ℤ))) :
    p.coeff 0 ≠ 0 := by
  intro hp0
  have hprefix := stationary_ringPolynomial_prefix_remainder_mem
    F 1 (R + 1) (by omega) rho hrho p
  have hone : (ringPolynomialOfPolynomial F 1 rho p : F) = 0 := by
    simp [ringPolynomialOfPolynomial, hp0]
  have hnum : (ringPolynomialOfPolynomial F (R + 1) rho p : F) ∈
      lattice F 1 := by
    simpa [hone] using hprefix
  have hinv : ((rho : F) ^ d)⁻¹ ∈ lattice F (-(d : ℤ)) := by
    rw [mem_lattice, ord_inv, ord_pow, ord_uniformizer F hrho]
    simp
  have hmodel0 := mul_mem_lattice F hnum hinv
  rw [show (1 : ℤ) + (-(d : ℤ)) = 1 - (d : ℤ) by omega] at hmodel0
  have hmodel : (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
      (rho : F) ^ d ∈ lattice F (1 - (d : ℤ)) := by
    simpa [div_eq_mul_inv] using hmodel0
  have herr : c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
      (rho : F) ^ d ∈ lattice F (1 - (d : ℤ)) :=
    lattice_antitone F (by omega) hrem
  have hcmem : c ∈ lattice F (1 - (d : ℤ)) := by
    simpa only [sub_add_cancel] using add_mem_lattice F herr hmodel
  rw [mem_lattice, hc] at hcmem
  have hbad : (1 - (d : ℤ) : ℤ) ≤ -(d : ℤ) := by exact_mod_cast hcmem
  omega

/-- The base-field coordinate theorem with its nonzero leading coefficient
retained, so downstream constructions need no leading-order assumption. -/
theorem exists_cform_coordinate_with_nonzero_leading
    (F : Type*) [Field F] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (e : ℤ) (he : 0 < e) (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (R d : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ∃ p : Polynomial (ResidueField F),
      p.natDegree < R + 1 ∧ p.coeff 0 ≠ 0 ∧
      c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
          (rho : F) ^ d ∈ lattice F (((R + 1 : ℕ) : ℤ) - (d : ℤ)) := by
  obtain ⟨p, hp, hrem⟩ :=
    exists_cform_coordinate F e he h3F R d hprec rho hrho c hc
  exact ⟨p, hp, cform_coordinate_coeff_zero_ne_zero F R d rho hrho c hc p hrem, hrem⟩

/-- The transported polynomial form retains its base-field provenance and
its nonzero first coefficient. -/
theorem exists_base_coefficient_laurent_polynomial_with_nonzero_leading
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : ℤ) (he : 0 < e) (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (R d : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ∃ p : Polynomial (ResidueField F),
      p.natDegree < R + 1 ∧ p.coeff 0 ≠ 0 ∧
      algebraMap F E c -
          ∑ i : Fin (R + 1),
            (teichmuller E (extensionResidueMap F E (p.coeff i.val)) : E) *
            (algebraMap F E (rho : F)) ^ ((i.val : ℤ) - (d : ℤ)) ∈
        lattice E (3 * ((R : ℤ) + 1 - (d : ℤ))) := by
  obtain ⟨p, hp, hp0, hrem⟩ :=
    exists_cform_coordinate_with_nonzero_leading F e he h3F R d hprec rho hrho c hc
  have hmap := algebraMap_sub_mem_lattice_ramification_three
    F E hram c ((ringPolynomialOfPolynomial F (R + 1) rho p : F) / (rho : F) ^ d)
      (((R + 1 : ℕ) : ℤ) - (d : ℤ)) hrem
  rw [algebraMap_scaledRingPolynomial_eq_laurent_sum
    F E hres hcharE (R + 1) d rho hrho p] at hmap
  refine ⟨p, hp, hp0, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hmap

/-- The coefficient-array form of the transported expansion also retains
the nonzero first digit. -/
theorem exists_base_coefficient_laurent_expansion_with_nonzero_leading
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (hcharE : CharP (ResidueField E) 3)
    (e : ℤ) (he : 0 < e) (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (R d : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ∃ b : Fin (R + 1) → ResidueField E,
      b ⟨0, Nat.zero_lt_succ R⟩ ≠ 0 ∧
      algebraMap F E c -
          ∑ i : Fin (R + 1), (teichmuller E (b i) : E) *
            (algebraMap F E (rho : F)) ^ ((i.val : ℤ) - (d : ℤ)) ∈
        lattice E (3 * ((R : ℤ) + 1 - (d : ℤ))) := by
  obtain ⟨p, _, hp0, hrem⟩ :=
    exists_base_coefficient_laurent_polynomial_with_nonzero_leading
      F E hram hres hcharE e he h3F R d hprec rho hrho c hc
  exact ⟨fun i => extensionResidueMap F E (p.coeff i.val),
    (map_ne_zero (extensionResidueMap F E)).2 hp0, hrem⟩

/-- The cubic-spaced finite Laurent polynomial has order `-3*d` when
its first coefficient is nonzero. -/
theorem finite_cubic_sum_nonzero_and_order
    {k : Type*} [Field k]
    (d R : ℕ) (b : Fin (R + 1) → k)
    (hb0 : b ⟨0, Nat.zero_lt_succ R⟩ ≠ 0) :
    let Y : k⸨X⸩ :=
      ∑ i : Fin (R + 1), HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (b i)
    Y ≠ 0 ∧ Y.order = -(3 * (d : ℤ)) := by
  classical
  dsimp only
  have hsum :
      (∑ i : Fin (R + 1),
        HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (b i)) =
        HahnSeries.single (-(3 * (d : ℤ))) 1 * dilatedFiniteJet R b := by
    rw [dilatedFiniteJet, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [HahnSeries.single_mul_single, one_mul]
    apply congrArg (fun n : ℤ => HahnSeries.single n (b i))
    omega
  have hdil : dilatedFiniteJet R b ≠ (0 : k⸨X⸩) := by
    apply HahnSeries.ne_zero_of_coeff_ne_zero
    rw [dilatedFiniteJet_coeff_zero]
    exact hb0
  have hs : HahnSeries.single (-(3 * (d : ℤ))) (1 : k) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  rw [hsum]
  refine ⟨mul_ne_zero hs hdil, ?_⟩
  rw [HahnSeries.order_mul hs hdil, HahnSeries.order_single one_ne_zero,
    dilatedFiniteJet_order_zero R b hb0, add_zero]

/-- Every cube root of the finite polynomial has the order required by the
normalized stationary calculation; no phase-order hypothesis is used. -/
theorem cube_nonzero_and_order_of_finite_cubic_sum
    {k : Type*} [Field k]
    (d R : ℕ) (b : Fin (R + 1) → k)
    (hb0 : b ⟨0, Nat.zero_lt_succ R⟩ ≠ 0)
    (C : k⸨X⸩)
    (hC : C ^ 3 =
      ∑ i : Fin (R + 1), HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (b i)) :
    C ≠ 0 ∧ C.order = -(d : ℤ) := by
  obtain ⟨hY0, hYord⟩ := finite_cubic_sum_nonzero_and_order d R b hb0
  have hC0 : C ≠ 0 := by
    intro hzero
    apply hY0
    rw [← hC, hzero]
    simp
  have horder := congrArg HahnSeries.order hC
  rw [HahnSeries.order_pow, hYord] at horder
  simp only [three_nsmul] at horder
  exact ⟨hC0, by omega⟩

/-- A base-field remainder and the actual valuation determine the order of
any cube root after applying an arbitrary residue-field embedding. -/
theorem cube_nonzero_and_order_of_cform_remainder
    (F : Type*) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {k : Type*} [Field k] (r : ResidueField F →+* k)
    (R d : ℕ) (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (p : Polynomial (ResidueField F))
    (hrem : c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) /
        (rho : F) ^ d ∈ lattice F (((R + 1 : ℕ) : ℤ) - (d : ℤ)))
    (C : k⸨X⸩)
    (hC : C ^ 3 = ∑ i : Fin (R + 1),
      HahnSeries.single (3 * ((i.val : ℤ) - (d : ℤ))) (r (p.coeff i.val))) :
    C ≠ 0 ∧ C.order = -(d : ℤ) := by
  have hp0 := cform_coordinate_coeff_zero_ne_zero F R d rho hrho c hc p hrem
  exact cube_nonzero_and_order_of_finite_cubic_sum d R
    (fun i => r (p.coeff i.val)) ((map_ne_zero r).2 hp0) C hC

end GL3LLC.StationaryBaseExpansionOrder
