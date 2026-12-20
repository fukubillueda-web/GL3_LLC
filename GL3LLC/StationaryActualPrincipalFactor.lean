import GL3LLC.StationaryPureCoefficientApproximation
import GL3LLC.StationaryPrincipalFactorStability
import GL3LLC.StationaryActualBetaOrder

open LanglandsFirstMainLemma
open scoped BigOperators

namespace GL3LLC.StationaryActualPrincipalFactor

open GL3LLC.LocalCorrectionCharacter
open GL3LLC.StationaryBaseCoefficientExpansion
open GL3LLC.StationaryActualCoefficientStability
open GL3LLC.StationaryActualDenominatorCoordinate
open GL3LLC.StationaryPureCoefficientApproximation
open GL3LLC.StationaryPrincipalFactorStability
open GL3LLC.StationaryActualBetaOrder
open GL3LLC.CubicStationaryArithmetic

/-! Full correction precision for the actual stationary principal factors.
The polynomial and its mapped residue coefficients are kept fixed throughout
the base-field approximation, norm replacement, and factor comparison. -/

variable (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  [CharP (ResidueField E) 3]

/-- The actual coefficient and the pure Laurent model agree at the full
minimum of the two source precisions; the order of the model is derived
from this agreement, rather than supplied as a separate hypothesis. -/
theorem actual_coefficient_pure_approximation_and_order
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (R d w : ℕ) (hw : 0 < w)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (hclose : algebraMap F E (rho : F) / (pi : E) ^ 3 - 1 ∈ lattice E (w : ℤ))
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (p : Polynomial (ResidueField F))
    (hbase : c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) / (rho : F) ^ d ∈
      lattice F (((R + 1 : ℕ) : ℤ) - d)) :
    let b : Fin (R + 1) → ResidueField E :=
      fun i => extensionResidueMap F E (p.coeff i.val)
    algebraMap F E c - pureCoefficientValue E d pi b ∈
        lattice E (min (3 * ((R : ℤ) + 1 - d)) ((w : ℤ) - 3 * d)) ∧
      ord E (pureCoefficientValue E d pi b) =
        ((-3 * (d : ℤ) : ℤ) : WithTop ℤ) := by
  let b : Fin (R + 1) → ResidueField E :=
    fun i => extensionResidueMap F E (p.coeff i.val)
  change algebraMap F E c - pureCoefficientValue E d pi b ∈ _ ∧ _
  have hmap := algebraMap_sub_mem_lattice_ramification_three
    F E hram c ((ringPolynomialOfPolynomial F (R + 1) rho p : F) / (rho : F) ^ d)
    (((R + 1 : ℕ) : ℤ) - d) hbase
  rw [algebraMap_scaledRingPolynomial_eq_laurent_sum
    F E hres inferInstance (R + 1) d rho hrho p] at hmap
  have hrem : algebraMap F E c -
      finiteLaurentValue E d (algebraMap F E (rho : F)) b ∈
        lattice E (3 * ((R : ℤ) + 1 - d)) := by
    simpa only [Nat.cast_add, Nat.cast_one, finiteLaurentValue, b] using hmap
  have hpure := coefficient_sub_pure_mem_lattice E R d w hw pi hpi
    (algebraMap F E (rho : F)) (algebraMap F E c) b hclose hrem
  have hcE : ord E (algebraMap F E c) =
      ((-3 * (d : ℤ) : ℤ) : WithTop ℤ) := by
    rw [ord_algebraMap, hram, hc]
    change (3 : ℕ) • ((-(d : ℤ) : ℤ) : WithTop ℤ) =
      ((-3 * (d : ℤ) : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul]
    norm_num [nsmul_eq_mul]
  refine ⟨hpure, ?_⟩
  exact pureCoefficientValue_order E R d w hw pi b (algebraMap F E c) hcE hpure

/-- At the canonical radius, replacing the actual base coefficient by its
pure Laurent model preserves the corresponding principal factor through
the full correction depth `3*w-m+1`, in either strict order case. -/
theorem actual_principal_factors_congruent_at_correction_depth
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (w m d : ℕ) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (hclose : algebraMap F E (rho : F) / (pi : E) ^ 3 - 1 ∈ lattice E (w : ℤ))
    (a : ResidueField E) (ha : a ≠ 0)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (p : Polynomial (ResidueField F))
    (hbase : c -
        (ringPolynomialOfPolynomial F (corrR m w + 1) rho p : F) / (rho : F) ^ d ∈
      lattice F (((corrR m w + 1 : ℕ) : ℤ) - d)) :
    let b : Fin (corrR m w + 1) → ResidueField E :=
      fun i => extensionResidueMap F E (p.coeff i.val)
    let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
    (3 * d < m →
      (1 + algebraMap F E c / beta) -
          (1 + pureCoefficientValue E d pi b / beta) ∈
        lattice E (3 * (w : ℤ) - (m : ℤ) + 1)) ∧
    (m < 3 * d →
      (1 + beta / algebraMap F E c) -
          (1 + beta / pureCoefficientValue E d pi b) ∈
        lattice E (3 * (w : ℤ) - (m : ℤ) + 1)) := by
  let b : Fin (corrR m w + 1) → ResidueField E :=
    fun i => extensionResidueMap F E (p.coeff i.val)
  let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
  change (3 * d < m → (1 + algebraMap F E c / beta) -
      (1 + pureCoefficientValue E d pi b / beta) ∈ _) ∧
    (m < 3 * d → (1 + beta / algebraMap F E c) -
      (1 + beta / pureCoefficientValue E d pi b) ∈ _)
  have hw : 0 < w := by omega
  obtain ⟨hrem, hmodel⟩ := actual_coefficient_pure_approximation_and_order
    F E hram hres (corrR m w) d w hw pi hpi rho hrho hclose c hc p hbase
  have hbeta : ord E beta = ((-(m : ℤ) : ℤ) : WithTop ℤ) :=
    teichmuller_uniformizer_zpow_order E m pi hpi a ha
  have hcE : ord E (algebraMap F E c) =
      ((-3 * (d : ℤ) : ℤ) : WithTop ℤ) := by
    rw [ord_algebraMap, hram, hc]
    change (3 : ℕ) • ((-(d : ℤ) : ℤ) : WithTop ℤ) =
      ((-3 * (d : ℤ) : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_nsmul]
    norm_num [nsmul_eq_mul]
  constructor
  · intro hlo
    have hfactor := low_principal_factor_sub_mem_lattice E beta
      (algebraMap F E c) (pureCoefficientValue E d pi b) m
      (min (3 * ((corrR m w : ℤ) + 1 - d)) ((w : ℤ) - 3 * d)) hbeta hrem
    obtain ⟨hbaseDepth, hnormDepth⟩ := low_principal_factor_correction_depths
      hmw hm3w hlo
    exact lattice_antitone E (by omega) hfactor
  · intro hhi
    have hfactor := high_principal_factor_sub_mem_lattice E beta
      (algebraMap F E c) (pureCoefficientValue E d pi b) m d
      (min (3 * ((corrR m w : ℤ) + 1 - d)) ((w : ℤ) - 3 * d))
      hbeta hcE hmodel hrem
    obtain ⟨hbaseDepth, hnormDepth⟩ := high_principal_factor_correction_depths
      hmw hm3w hhi
    exact lattice_antitone E (by omega) hfactor

end GL3LLC.StationaryActualPrincipalFactor
