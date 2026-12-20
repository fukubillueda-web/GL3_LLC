import GL3LLC.StationaryActualPrincipalFactor
import GL3LLC.StationaryActualPrincipalUnits
import GL3LLC.StationaryPurePrincipalCoordinate
import GL3LLC.StationaryCorrectionCoordinateEvaluation
import GL3LLC.StationaryCorrectionDepth
import GL3LLC.StationaryCorrection

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryActualKappaEvaluation

open GL3LLC.LocalCorrectionCharacter GL3LLC.CorrectionCharacter
open GL3LLC.ResidualCharThree GL3LLC.FormalResidue
open GL3LLC.ManuscriptCorrectionCharacter GL3LLC.CubicStationaryArithmetic
open GL3LLC.StationaryBaseExpansionOrder
open GL3LLC.StationaryActualPrincipalFactor GL3LLC.StationaryActualPrincipalUnits
open GL3LLC.StationaryPurePrincipalCoordinate
open GL3LLC.StationaryCorrectionCoordinateEvaluation GL3LLC.StationaryCorrectionDepth
open GL3LLC.StationaryCorrection

set_option maxHeartbeats 4000000 in
/-- Evaluate the actual correction character on the manuscript's principal
factor, in either denominator-order case. Both the full-depth comparison
and the formal coordinate are constructed from the same base polynomial. -/
theorem exists_actual_principal_kappa_evaluation
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (e : ℤ) (he : 0 < e)
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w m d : ℕ) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hwE : (w : ℤ) ≤ 3 * e)
    (psi0 : FiniteAddChar (ZMod 3))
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
      lattice F (((corrR m w + 1 : ℕ) : ℤ) - d))
    (C A W D : (ResidueField E)⸨X⸩)
    (hC : C ^ 3 = ∑ i : Fin (corrR m w + 1),
      HahnSeries.single (3 * ((i.val : ℤ) - d))
        (extensionResidueMap F E (p.coeff i.val)))
    (hA0 : A ≠ 0) (hAord : A.order = 0)
    (hD0 : D ≠ 0) (hDord : D.order = (w : ℤ)) (hAW : A ^ 3 = W) :
    let n := 3 * w - m
    let H := actualNegativeCorrectionCoefficient (m : ℤ) a W D
    let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
    ∃ (hn : 0 < n) (hprec : ((n + 1 : ℕ) : ℤ) ≤ 3 * e)
      (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) (u : (ringOfIntegers E)ˣ),
      ((u : ringOfIntegers E) : E) =
        (if 3 * d < m then 1 + algebraMap F E c / beta
         else 1 + beta / algebraMap F E c) ∧
      kappaBeta E (3 * e) (by omega) h3E pi hpi
        (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
        H n hn hprec hH hHord
        (((unitGroupMulEquivRingOfIntegers E).symm u : unitGroup E) : Eˣ) =
        correctionValue (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
          H (phase (m : ℤ) a C) := by
  dsimp only
  have hm : ¬ (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hprime
  have hW0 : W ≠ 0 := by rw [← hAW]; exact pow_ne_zero 3 hA0
  have hWord : W.order = 0 := by rw [← hAW, HahnSeries.order_pow, hAord]; simp
  obtain ⟨hH, hHord⟩ := actual_correction_nonzero_and_order
    m w hprime hm3w a ha W D hW0 hD0 hWord hDord
  obtain ⟨hn, hprec⟩ := correction_precision m w e hmw hm3w hprime hwE
  let H := actualNegativeCorrectionCoefficient (m : ℤ) a W D
  let n := 3 * w - m
  let b : Fin (corrR m w + 1) → ResidueField E :=
    fun i => extensionResidueMap F E (p.coeff i.val)
  have hp0 := cform_coordinate_coeff_zero_ne_zero F (corrR m w) d rho hrho c hc p hbase
  have hb0 : b ⟨0, Nat.zero_lt_succ (corrR m w)⟩ ≠ 0 :=
    (map_ne_zero (extensionResidueMap F E)).2 hp0
  have hC0 := (cube_nonzero_and_order_of_cform_remainder
    F (extensionResidueMap F E) (corrR m w) d rho hrho c hc p hbase C hC).1
  obtain ⟨hunitLow, hunitHigh⟩ := actual_principal_ring_units
    F E hram m d pi hpi a ha c hc
  obtain ⟨hcloseLow, hcloseHigh⟩ := actual_principal_factors_congruent_at_correction_depth
    F E hram hres w m d hmw hm3w pi hpi rho hrho hclose a ha c hc p hbase
  have hbaseFormal := stationaryCorrection_residue_bridge_absoluteTrace
    psi0 (m : ℤ) hm a ha A W C D hD0 hAW
  refine ⟨hn, hprec, hH, hHord, ?_⟩
  by_cases hlo : 3 * d < m
  · obtain ⟨actual, hactual⟩ := hunitLow hlo
    obtain ⟨model, v, hmodel, hv, hcoord⟩ := exists_low_pure_principal_coordinate
      E (3 * e) (by omega) h3E (n + 1) (by omega) hprec
      m d (corrR m w) hlo pi hpi a ha b hb0 C hC
    have herror : ((actual : ringOfIntegers E) : E) -
        ((model : ringOfIntegers E) : E) ∈ lattice E ((n + 1 : ℕ) : ℤ) := by
      rw [hactual, hmodel]
      have hdepth : ((n + 1 : ℕ) : ℤ) = 3 * (w : ℤ) - m + 1 := by dsimp [n]; omega
      rw [hdepth]
      exact hcloseLow hlo
    have heval := ringUnitCorrectionCharacter_eq_of_approximate_coordinate
      E (3 * e) (by omega) h3E pi hpi
      (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
      H n hn hprec hH hHord actual model v herror hcoord
    have hfactor := stationaryCorrection_monomial_unit_absoluteTrace
      psi0 (m : ℤ) hm a ha A W C D hD0 hAW
    refine ⟨actual, ?_, ?_⟩
    · simpa only [if_pos hlo] using hactual
    · rw [kappaBeta_on_ring_unit]
      rw [hv] at heval
      exact heval.trans (hfactor.trans hbaseFormal.symm)
  · have hhi : m < 3 * d := by
      have hne := three_not_dvd_neq_three_mul (d := d) hprime
      omega
    obtain ⟨actual, hactual⟩ := hunitHigh hhi
    obtain ⟨model, v, hmodel, hv, hcoord⟩ := exists_high_pure_principal_coordinate
      E (3 * e) (by omega) h3E (n + 1) (by omega) hprec
      m d (corrR m w) hhi pi hpi a ha b hb0 C hC
    have herror : ((actual : ringOfIntegers E) : E) -
        ((model : ringOfIntegers E) : E) ∈ lattice E ((n + 1 : ℕ) : ℤ) := by
      rw [hactual, hmodel]
      have hdepth : ((n + 1 : ℕ) : ℤ) = 3 * (w : ℤ) - m + 1 := by dsimp [n]; omega
      rw [hdepth]
      exact hcloseHigh hhi
    have heval := ringUnitCorrectionCharacter_eq_of_approximate_coordinate
      E (3 * e) (by omega) h3E pi hpi
      (absoluteTraceAddCharThreeUnits (ResidueField E) psi0)
      H n hn hprec hH hHord actual model v herror hcoord
    have hfactor := stationaryCorrection_cube_unit_absoluteTrace
      psi0 (m : ℤ) hm a ha A W C D hD0 hAW hC0
    refine ⟨actual, ?_, ?_⟩
    · simpa only [if_neg hlo] using hactual
    · rw [kappaBeta_on_ring_unit]
      rw [hv] at heval
      exact heval.trans (hfactor.trans hbaseFormal.symm)

end GL3LLC.StationaryActualKappaEvaluation
