import GL3LLC.StationaryBaseDenominatorCoordinate
import GL3LLC.StationaryPrescribedQuadraticEvaluation
import GL3LLC.StationaryActualBetaOrder
import GL3LLC.StationaryFormalPhaseOrder
import GL3LLC.StationaryQuadraticFormalDepth

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StationaryActualQuadraticEvaluation

open GL3LLC.LocalCorrectionCharacter GL3LLC.CorrectionCharacter
open GL3LLC.ResidualCharThree GL3LLC.LaurentSupport
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryBaseCoefficientExpansion GL3LLC.StationaryBaseExpansionOrder
open GL3LLC.StationaryActualDenominatorCoordinate
open GL3LLC.StationaryActualBetaOrder GL3LLC.StationaryFormalPhaseOrder
open GL3LLC.StationaryQuadraticFormalDepth
open GL3LLC.StationaryPrescribedQuadraticEvaluation
open GL3LLC.CubicStationaryArithmetic

set_option maxHeartbeats 4000000

/-- The selected quadratic phase at the manuscript's actual denominator.
The only coefficient input is the base-field finite expansion remainder.
The denominator coordinate, both denominator orders, and quadratic depth
are all proved from that data; no quadratic coordinate is assumed. -/
theorem quadratic_phase_at_actual_denominator
    (F E : Type*) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
    [CharP (ResidueField E) 3]
    (hram : ramificationIndex F E = 3) (hres : residueDegree F E = 1)
    (e : ℤ) (he : 0 < e)
    (h3E : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w m d j R : ℕ) (hprime : ¬ 3 ∣ m)
    (hprec : ((R + 1 : ℕ) : ℤ) ≤ e) (hR : d - j ≤ R)
    (hj : j + w + d ≤ S m d) (hRw : R < w)
    (hgap : w + 2 * d ≤ R + S m d)
    (psi0 : FiniteAddChar (ZMod 3))
    (hPsi : absoluteTraceAddCharThree (ResidueField E) psi0 ≠ 1)
    (psiE : LocalAddCharData E) (hcond : psiE.conductor = (w : ℤ) - 1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (hclose : algebraMap F E (rho : F) / (pi : E) ^ 3 - 1 ∈ lattice E (w : ℤ))
    (a : ResidueField E) (ha : a ≠ 0)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (p : Polynomial (ResidueField F))
    (hbase : c - (ringPolynomialOfPolynomial F (R + 1) rho p : F) / (rho : F) ^ d ∈
      lattice F (((R + 1 : ℕ) : ℤ) - d))
    (C Q A D : (ResidueField E)⸨X⸩)
    (hC : C ^ 3 = ∑ i : Fin (R + 1),
      HahnSeries.single (3 * ((i.val : ℤ) - d))
        (extensionResidueMap F E (p.coeff i.val)))
    (hD : D ≠ 0)
    (hDcoord : D = shiftedFiniteJet (w : ℤ) R
      (canonicalExtensionJet E e he h3E w R hprec
        (absoluteTraceAddCharThree (ResidueField E) psi0) hPsi psiE hcond pi hpi))
    (hDQ : D * Q = C * A)
    (hQord : -((w + d : ℕ) : ℤ) ≤ Q.order) :
    (psiE.character
      (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
        ((2 : E) * ((teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) +
          algebraMap F E c)))) : ℂ) =
      (absoluteTraceAddCharThreeUnits (ResidueField E) psi0
        (-logResidue (C ^ 2 * A ^ 2 /
          ((2 : (ResidueField E)⸨X⸩) * GL3LLC.FormalResidue.phase (m : ℤ) a C * D))) : ℂ) := by
  have hm : ¬ (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hprime
  obtain ⟨hC0, hCord⟩ := cube_nonzero_and_order_of_cform_remainder
    F (extensionResidueMap F E) R d rho hrho c hc p hbase C hC
  have hphaseord := formal_phase_order_eq_neg_S m d hprime a ha C hC0 hCord
  obtain ⟨hx, h2⟩ := actual_beta_add_base_and_two_orders
    F E m d hprime hram pi hpi a ha c hc
  have hmap := GL3LLC.StationaryActualCoefficientStability.algebraMap_sub_mem_lattice_ramification_three
    F E hram c ((ringPolynomialOfPolynomial F (R + 1) rho p : F) / (rho : F) ^ d)
    (((R + 1 : ℕ) : ℤ) - d) hbase
  rw [algebraMap_scaledRingPolynomial_eq_laurent_sum
    F E hres inferInstance (R + 1) d rho hrho p] at hmap
  let b : Fin (R + 1) → ResidueField E :=
    fun i => extensionResidueMap F E (p.coeff i.val)
  have hSm : m ≤ S m d := Nat.le_max_left _ _
  have hSd : 3 * d ≤ S m d := Nat.le_max_right _ _
  have hrem : algebraMap F E c -
      finiteLaurentValue E d (algebraMap F E (rho : F)) b ∈
        lattice E ((R : ℤ) + 1 - S m d) := by
    apply lattice_antitone E
      (by omega : (R : ℤ) + 1 - S m d ≤ 3 * ((R : ℤ) + 1 - d))
    simpa only [Nat.cast_add, Nat.cast_one, finiteLaurentValue, b] using hmap
  obtain ⟨z, hz, hcoord⟩ := exists_actual_scaled_denominator_coordinate
    E e he h3E R m d (S m d) (R + 1) w hprec hSm hSd hRw pi hpi
    (algebraMap F E (rho : F)) hclose a b (algebraMap F E c) hrem C hC
  obtain ⟨s, hs⟩ := exists_quadratic_scaling_shift w d R (S m d) hgap
  have hYord := negative_quadratic_phase_order_lower_bound
    w d R (S m d) (m : ℤ) hm a ha C Q hphaseord hQord hgap
  exact selectedQFieldAtRadius_quadratic_phase_evaluation_of_prescribed_denominator_coordinate
    E e he h3E w d j R (S m d) s hprec hR hs hj psi0 hPsi psiE hcond pi hpi
    (m : ℤ) hm a ha C Q A D hD hDcoord hDQ hphaseord hQord hYord
    _ z hz hcoord h2 hx hgap

end GL3LLC.StationaryActualQuadraticEvaluation
