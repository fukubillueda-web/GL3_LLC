import GL3LLC.StationaryBaseDenominatorCoordinate

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryPureCoefficientApproximation

open GL3LLC.LocalCorrectionCharacter
open GL3LLC.StationaryActualDenominatorCoordinate
open GL3LLC.StationaryNormUniformizerPowers
open GL3LLC.StationaryBaseCoefficientExpansion

noncomputable section

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- The finite coefficient model in pure powers of the extension uniformizer. -/
def pureCoefficientValue {N : ℕ} (d : ℕ) (pi : ringOfIntegers E)
    (b : Fin N → ResidueField E) : E :=
  ∑ i : Fin N, (teichmuller E (b i) : E) *
    (pi : E) ^ (3 * ((i.val : ℤ) - d))

/-- Keep the full error depth before scaling the stationary denominator.
This stronger estimate is needed for the correction character itself. -/
theorem coefficient_sub_pure_mem_lattice
    (R d w : ℕ) (hw : 0 < w)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (rho c : E) (b : Fin (R + 1) → ResidueField E)
    (hclose : rho / (pi : E) ^ 3 - 1 ∈ lattice E (w : ℤ))
    (hrem : c - finiteLaurentValue E d rho b ∈
      lattice E (3 * ((R : ℤ) + 1 - d))) :
    c - pureCoefficientValue E d pi b ∈
      lattice E (min (3 * ((R : ℤ) + 1 - d)) ((w : ℤ) - 3 * d)) := by
  have hnorm := finite_laurent_norm_replacement_fintype_scaled E
    rho (pi : E) (w : ℤ) (d : ℤ) 0 (by omega)
    (ord_uniformizer E hpi) hclose
    (fun i : Fin (R + 1) => teichmuller E (b i))
    (fun i : Fin (R + 1) => (i.val : ℤ) - d) (by intro i; omega)
  have hnorm' : finiteLaurentValue E d rho b - pureCoefficientValue E d pi b ∈
      lattice E ((w : ℤ) - 3 * d) := by
    simpa only [zpow_zero, mul_one, zero_sub, neg_add_eq_sub,
      finiteLaurentValue, pureCoefficientValue] using hnorm
  have hsum := add_mem_lattice E
    (lattice_antitone E (min_le_left _ _) hrem)
    (lattice_antitone E (min_le_right _ _) hnorm')
  simpa only [sub_add_sub_cancel] using hsum

/-- The finite pure-power model has the same order as the actual
coefficient: both approximation errors are strictly deeper than `-3*d`. -/
theorem pureCoefficientValue_order
    (R d w : ℕ) (hw : 0 < w)
    (pi : ringOfIntegers E) (b : Fin (R + 1) → ResidueField E)
    (c : E) (hc : ord E c = ((-3 * (d : ℤ)) : WithTop ℤ))
    (hrem : c - pureCoefficientValue E d pi b ∈
      lattice E (min (3 * ((R : ℤ) + 1 - d)) ((w : ℤ) - 3 * d))) :
    ord E (pureCoefficientValue E d pi b) = ((-3 * (d : ℤ)) : WithTop ℤ) := by
  have herr : ((-3 * (d : ℤ)) : WithTop ℤ) <
      ord E (c - pureCoefficientValue E d pi b) := by
    have hdepth : -3 * (d : ℤ) <
        min (3 * ((R : ℤ) + 1 - d)) ((w : ℤ) - 3 * d) := by omega
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hdepth) hrem
  have hneg : ord E (-(c - pureCoefficientValue E d pi b)) =
      ord E (c - pureCoefficientValue E d pi b) := ord_neg E _
  have hne : ord E c ≠ ord E (-(c - pureCoefficientValue E d pi b)) := by
    rw [hc, hneg]
    exact ne_of_lt herr
  have hid : pureCoefficientValue E d pi b = c + -(c - pureCoefficientValue E d pi b) := by ring
  rw [hid, ord_add_eq_min E hne, hc, hneg, min_eq_left (le_of_lt herr)]

end

end GL3LLC.StationaryPureCoefficientApproximation
