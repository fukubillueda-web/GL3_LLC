import GL3LLC.StationaryActualDenominatorCoordinate
import GL3LLC.StationaryBaseExpansionOrder
import GL3LLC.StationaryNormUniformizerChoice

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryBaseDenominatorCoordinate

open GL3LLC.LocalCorrectionCharacter GL3LLC.TruncatedCorrection
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryScaledDenominatorPolynomial
open GL3LLC.StationaryActualDenominatorCoordinate
open GL3LLC.StationaryBaseCoefficientExpansion
open GL3LLC.StationaryBaseExpansionOrder
open GL3LLC.StationaryNormUniformizerChoice

noncomputable section

variable (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  [CharP (ResidueField E) 3]

/-- Construct the linear denominator coordinate from the actual base-field
coefficient. Neither its finite expansion nor its Laurent cube root nor the
coordinate is assumed. The coefficients retain their base-field provenance. -/
theorem exists_base_field_denominator_coordinate
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R m d S w : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hm : m ≤ S) (hd : 3 * d ≤ S) (hRw : R < w)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (hclose : algebraMap F E (rho : F) / (pi : E) ^ 3 - 1 ∈ lattice E (w : ℤ))
    (a : ResidueField E) (c : F)
    (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ∃ (p : Polynomial (ResidueField F)) (C : (ResidueField E)⸨X⸩),
      p.natDegree < R + 1 ∧ p.coeff 0 ≠ 0 ∧
      c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) / (rho : F) ^ d ∈
        lattice F (((R + 1 : ℕ) : ℤ) - d) ∧
      C ≠ 0 ∧ C.order = -(d : ℤ) ∧
      C ^ 3 = ∑ i : Fin (R + 1),
        HahnSeries.single (3 * ((i.val : ℤ) - d))
          (extensionResidueMap F E (p.coeff i.val)) ∧
      ∃ z : ringOfIntegers E,
        (z : E) = ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
          algebraMap F E c) * ((2 : E) * (pi : E) ^ S) ∧
        truncatedDVREquiv E (3 * e) (by omega) h3E (R + 1)
            (by omega) (by omega) pi hpi
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1)) z) =
          Ideal.Quotient.mk (truncationIdeal (ResidueField E) (R + 1))
            (PowerSeries.C (2 : ResidueField E) *
              scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase (m : ℤ) a C)) := by
  obtain ⟨p, hp, hp0, hbase⟩ := exists_cform_coordinate_with_nonzero_leading
    F e he h3F R d hprec rho hrho c hc
  have hmap := GL3LLC.StationaryActualCoefficientStability.algebraMap_sub_mem_lattice_ramification_three
    F E hram c ((ringPolynomialOfPolynomial F (R + 1) rho p : F) / (rho : F) ^ d)
    (((R + 1 : ℕ) : ℤ) - d) hbase
  rw [algebraMap_scaledRingPolynomial_eq_laurent_sum
    F E hres inferInstance (R + 1) d rho hrho p] at hmap
  let b : Fin (R + 1) → ResidueField E :=
    fun i => extensionResidueMap F E (p.coeff i.val)
  obtain ⟨C, hC⟩ := exists_cube_eq_finite_cubic_sum d (R + 1) b
  have hb0 : b ⟨0, Nat.zero_lt_succ R⟩ ≠ 0 :=
    (map_ne_zero (extensionResidueMap F E)).2 hp0
  obtain ⟨hC0, hCord⟩ := cube_nonzero_and_order_of_finite_cubic_sum d R b hb0 C hC
  have hrem' : algebraMap F E c -
      finiteLaurentValue E d (algebraMap F E (rho : F)) b ∈
        lattice E ((R : ℤ) + 1 - S) := by
    apply lattice_antitone E
      (by omega : (R : ℤ) + 1 - S ≤ 3 * ((R : ℤ) + 1 - d))
    simpa only [Nat.cast_add, Nat.cast_one, finiteLaurentValue, b] using hmap
  obtain ⟨z, hz, hcoord⟩ := exists_actual_scaled_denominator_coordinate
    E e he h3E R m d S (R + 1) w hprec hm hd hRw pi hpi
    (algebraMap F E (rho : F)) hclose a b (algebraMap F E c) hrem' C hC
  exact ⟨p, C, hp, hp0, hbase, hC0, hCord, hC, z, hz, hcoord⟩

/-- Use the actual norm uniformizer and the proved cubic different estimate
to construct the coordinate of the manuscript's prescribed `beta+c`. -/
theorem exists_norm_denominator_coordinate
    [Module.Free F E] [Algebra.IsSeparable F E]
    (hdegree : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (e : ℤ) (he : 0 < e)
    (h3F : ord F (3 : F) = (e : WithTop ℤ))
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R m d S w : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hm : m ≤ S) (hd : 3 * d ≤ S) (hRw : R < w)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
        (((w : ℤ) + 2) : WithTop ℤ))
    (a : ResidueField E) (c : F)
    (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ)) :
    ∃ (rho : ringOfIntegers F) (p : Polynomial (ResidueField F))
      (C : (ResidueField E)⸨X⸩),
      (rho : F) = Algebra.norm F (pi : E) ∧
      (ValuativeRel.valuation F).IsUniformizer (rho : F) ∧
      p.natDegree < R + 1 ∧ p.coeff 0 ≠ 0 ∧
      c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) / (rho : F) ^ d ∈
        lattice F (((R + 1 : ℕ) : ℤ) - d) ∧
      C ≠ 0 ∧ C.order = -(d : ℤ) ∧
      C ^ 3 = ∑ i : Fin (R + 1),
        HahnSeries.single (3 * ((i.val : ℤ) - d))
          (extensionResidueMap F E (p.coeff i.val)) ∧
      ∃ z : ringOfIntegers E,
        (z : E) = ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
          algebraMap F E c) * ((2 : E) * (pi : E) ^ S) ∧
        truncatedDVREquiv E (3 * e) (by omega) h3E (R + 1)
            (by omega) (by omega) pi hpi
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1)) z) =
          Ideal.Quotient.mk (truncationIdeal (ResidueField E) (R + 1))
            (PowerSeries.C (2 : ResidueField E) *
              scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase (m : ℤ) a C)) := by
  have hfund := finrank_eq_ramificationIndex_mul_residueDegree F E
  have hram : ramificationIndex F E = 3 := by
    rw [hdegree, hres, mul_one] at hfund
    omega
  obtain ⟨rho, hnorm, hrho, hclose⟩ := exists_norm_uniformizer_with_depth
    F E hdegree hres hchar (by norm_num) pi hpi (w : ℤ) hderiv
  obtain ⟨p, C, hdata⟩ := exists_base_field_denominator_coordinate F E hram hres e he h3F h3E
    R m d S w hprec hm hd hRw pi hpi rho hrho hclose a c hc
  exact ⟨rho, p, C, hnorm, hrho, hdata⟩

end

end GL3LLC.StationaryBaseDenominatorCoordinate
