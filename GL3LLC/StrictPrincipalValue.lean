import GL3LLC.StrictCubicKappaValue
import GL3LLC.StationaryCorrectionCoordinateEvaluation
import GL3LLC.StationarySharedCoefficientModel

/-!
# Strict correction at a principal unit of arbitrary positive depth

The depth of the principal unit is independent of the truncation precision.
The logarithmic derivative of its formal representative also gives the
compatibility of the value with a change of residue field.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries

namespace GL3LLC.StrictCubicKappa

open LocalCorrectionCharacter TruncatedCorrection CorrectionCharacter
open StationaryCorrectionCoordinateEvaluation StationarySharedCoefficientModel
open StrictKappaTransportCompatibility LaurentSupport

/-- Evaluate the continuous correction on a single Teichmüller digit
at any positive depth, including depths beyond the truncation. -/
theorem continuousKappa_principal
    (E : Type) [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e) (h3 : ord E (3 : E) = (e : WithTop ℤ))
    (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Psi : AddChar (ResidueField E) ℂˣ) (H : (ResidueField E)⸨X⸩)
    (n : ℕ) (hn : 0 < n) (hprec : ((n + 1 : ℕ) : ℤ) ≤ e)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (r : ℕ) (hr : 0 < r) (z : ResidueField E) (u : Eˣ)
    (hu : (u : E) = 1 + (teichmuller E z : E) * (pi : E)^r) :
    continuousKappa E e he h3 pi hpi Psi H n hn hprec hH hHord u =
      correctionValue Psi H (principalUnit (r : ℤ) z) := by
  let uO := localPrincipalRingUnit E pi hpi r hr z
  let v := (unitGroupMulEquivRingOfIntegers E).symm uO
  have huv : u = (v : Eˣ) := by
    apply Units.ext
    change (u : E) = ((unitGroupMulEquivRingOfIntegers E v : ringOfIntegers E) : E)
    rw [show unitGroupMulEquivRingOfIntegers E v = uO from
      (unitGroupMulEquivRingOfIntegers E).apply_symm_apply uO]
    simpa [uO] using hu
  rw [huv, ← coe_principalPowerSeriesUnit r z hr]
  refine (kappaBeta_on_ring_unit E e he h3 pi hpi Psi H n hn hprec hH hHord uO).trans ?_
  apply ringUnitCorrectionCharacter_eq_of_coordinate
  rw [show (uO : ringOfIntegers E) = _ from localPrincipalRingUnit_val E pi hpi r hr z,
    principalPowerSeriesUnit_val, PowerSeries.monomial_eq_C_mul_X_pow]
  simp only [map_add, map_one, map_mul, map_pow, truncatedDVREquiv_teichmuller,
    truncatedDVREquiv_uniformizer]

/-- Transport a principal-unit value by the residue-field isomorphism
identifying the two additive characters. -/
theorem correctionValue_principal_transport
    {k k' : Type*} [Field k] [Field k']
    (rho : k' ≃+* k) (Psi : AddChar k ℂˣ) (Psi' : AddChar k' ℂˣ)
    (hPsi : ∀ z : k', Psi (rho z) = Psi' z)
    (H' : k'⸨X⸩) (r : ℕ) (hr : 0 < r) (z' : k') :
    correctionValue Psi (residueLaurentTransport rho H') (principalUnit (r : ℤ) (rho z')) =
      correctionValue Psi' H' (principalUnit (r : ℤ) z') := by
  have hres (f : k'⸨X⸩) : rho (logResidue f) = logResidue (residueLaurentTransport rho f) := rfl
  have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
  unfold correctionValue correctionExponent
  rw [← hPsi, map_neg rho, hres, map_mul (residueLaurentTransport rho),
    logDerivative_principalUnit _ _ hr',
    logDerivative_principalUnit _ _ hr', map_div₀]
  simp only [principalUnit, map_add, map_one, residueLaurentTransport_single, map_mul,
    map_intCast]

end GL3LLC.StrictCubicKappa
