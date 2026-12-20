import GL3LLC.StrictKappaFiniteJetBridge
import Mathlib.Tactic

open scoped LaurentSeries PowerSeries BigOperators
open HahnSeries

namespace GL3LLC.StrictKappaTransportCompatibility

open GL3LLC.StrictKappaFiniteJetBridge
open GL3LLC.StrictKappaParameterChange
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.TruncatedCorrection
open GL3LLC.CorrectionCharacter
open GL3LLC.LaurentSupport
open GL3LLC.FormalResidue

variable {k k' : Type*} [Field k] [Field k']

private def coeffRingHom (rho : k' ≃+* k) : k' →ₙ+* k :=
  { toFun := rho
    map_zero' := rho.map_zero
    map_add' := rho.map_add
    map_mul' := rho.map_mul }

private noncomputable def transportLaurent (rho : k' ≃+* k) :
    k'⸨X⸩ →+* k⸨X⸩ where
  toFun f := HahnSeries.map f (coeffRingHom rho)
  map_one' := by
    exact HahnSeries.map_one rho.toRingHom.toMonoidWithZeroHom
  map_mul' f g := by
    exact HahnSeries.map_mul (coeffRingHom rho)
  map_zero' := by
    exact HahnSeries.map_zero rho.toRingHom.toZeroHom
  map_add' f g := by
    apply HahnSeries.ext
    funext i
    simp [HahnSeries.map]

private noncomputable def transportLaurentEquiv (rho : k' ≃+* k) :
    k'⸨X⸩ ≃+* k⸨X⸩ where
  toFun f := HahnSeries.map f (coeffRingHom rho)
  map_mul' f g := by
    exact HahnSeries.map_mul (coeffRingHom rho)
  map_add' f g := by
    apply HahnSeries.ext
    funext i
    simp [HahnSeries.map]
  invFun f := HahnSeries.map f (coeffRingHom rho.symm)
  left_inv f := by
    apply HahnSeries.ext
    funext i
    change rho.symm (rho (f.coeff i)) = f.coeff i
    exact rho.symm_apply_apply _
  right_inv f := by
    apply HahnSeries.ext
    funext i
    change rho (rho.symm (f.coeff i)) = f.coeff i
    exact rho.apply_symm_apply _

@[simp] private theorem transportLaurent_coeff (rho : k' ≃+* k)
    (f : k'⸨X⸩) (i : ℤ) :
    (transportLaurent rho f).coeff i = rho (f.coeff i) := by
  change (HahnSeries.map f rho.toRingHom).coeff i = _
  rfl

private theorem transportLaurent_derivative (rho : k' ≃+* k) (f : k'⸨X⸩) :
    transportLaurent rho (LaurentSeries.derivative k' f) =
      LaurentSeries.derivative k (transportLaurent rho f) := by
  apply HahnSeries.ext
  funext i
  simp [GL3LLC.LaurentSupport.derivative_coeff, HahnSeries.map]

private theorem transportLaurentEquiv_derivative (rho : k' ≃+* k)
    (f : k'⸨X⸩) :
    (transportLaurentEquiv rho) (LaurentSeries.derivative k' f) =
      LaurentSeries.derivative k (transportLaurentEquiv rho f) := by
  exact transportLaurent_derivative rho f

private theorem transportLaurent_logDerivative (rho : k' ≃+* k) (f : k'⸨X⸩)
    (_hf : f ≠ 0) :
    transportLaurent rho (logDerivative f) =
      logDerivative (transportLaurent rho f) := by
  unfold logDerivative
  change (HahnSeries.map
      (HahnSeries.single 1 1 * LaurentSeries.derivative k' f / f)
      (coeffRingHom rho)) = _
  have hsingle : (transportLaurentEquiv rho) (HahnSeries.single 1 1) =
      (HahnSeries.single 1 1 : k⸨X⸩) := by
    classical
    apply HahnSeries.ext
    funext i
    change rho (((HahnSeries.single 1 1 : k'⸨X⸩).coeff i)) =
      (HahnSeries.single 1 1 : k⸨X⸩).coeff i
    by_cases hi : i = 1 <;> simp [HahnSeries.coeff_single, hi]
  change (transportLaurentEquiv rho)
      (HahnSeries.single 1 1 * LaurentSeries.derivative k' f / f) = _
  simp only [div_eq_mul_inv, map_mul, map_inv₀, hsingle]
  rw [transportLaurentEquiv_derivative]
  rfl

private theorem transportLaurent_logResidue (rho : k' ≃+* k) (f : k'⸨X⸩) :
    logResidue (transportLaurent rho f) = rho (logResidue f) := rfl

private theorem transportLaurent_correctionExponent (rho : k' ≃+* k)
    (H f : k'⸨X⸩) (hf : f ≠ 0) :
    correctionExponent (transportLaurent rho H)
      (transportLaurent rho f) =
      rho (correctionExponent H f) := by
  unfold correctionExponent
  rw [← transportLaurent_logDerivative rho f hf]
  rw [← map_mul]
  rw [transportLaurent_logResidue]
  simp

private theorem transportLaurent_correctionValue
    (rho : k' ≃+* k) (Psi : AddChar k ℂˣ) (Psi' : AddChar k' ℂˣ)
    (hPsi : ∀ z : k', Psi (rho z) = Psi' z)
    (H f : k'⸨X⸩) (hf : f ≠ 0) :
    correctionValue Psi (transportLaurent rho H)
        (transportLaurent rho f) =
      correctionValue Psi' H f := by
  unfold correctionValue
  rw [transportLaurent_correctionExponent rho H f hf]
  exact hPsi _

/- The coefficientwise residue-field transport on Laurent series.  Its
   formal properties are proved below, rather than being supplied as a
   character-level compatibility assumption. -/
noncomputable def residueLaurentTransport (rho : k' ≃+* k) :
    k'⸨X⸩ →+* k⸨X⸩ :=
  transportLaurent rho

private theorem transportPowerSeries_coe
    (rho : k' ≃+* k) (u : (k'⟦X⟧)ˣ) :
    transportLaurent rho ((u : k'⟦X⟧) : k'⸨X⸩) =
      ((transportPowerSeriesUnits rho u : k⟦X⟧) : k⸨X⸩) := by
  apply HahnSeries.ext
  funext i
  cases i with
  | ofNat n =>
      simp [transportLaurent, transportPowerSeriesUnits, coeffRingHom,
        PowerSeries.coeff_map]
      rfl
  | negSucc n =>
      change rho ((ofPowerSeries ℤ k' (u : k'⟦X⟧)).coeff (Int.negSucc n)) =
        (ofPowerSeries ℤ k (PowerSeries.map rho.toRingHom
          (u : k'⟦X⟧))).coeff (Int.negSucc n)
      simp [PowerSeries.coeff_coe]

private theorem powerSeriesCorrectionCharacter_transport
    (rho : k' ≃+* k) (Psi : AddChar k ℂˣ) (Psi' : AddChar k' ℂˣ)
    (hPsi : ∀ z : k', Psi (rho z) = Psi' z)
    (H' : k'⸨X⸩) (u : (k'⟦X⟧)ˣ) :
    powerSeriesCorrectionCharacter Psi (transportLaurent rho H')
        (transportPowerSeriesUnits rho u) =
      powerSeriesCorrectionCharacter Psi' H' u := by
  rw [powerSeriesCorrectionCharacter_apply,
    powerSeriesCorrectionCharacter_apply]
  have hcoe := transportPowerSeries_coe rho u
  have hval := transportLaurent_correctionValue rho Psi Psi' hPsi H'
    ((u : k'⟦X⟧) : k'⸨X⸩) (by
      have hne := (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k')).ne
        (Units.ne_zero u)
      simpa only [map_zero] using hne)
  have harg : correctionValue Psi (transportLaurent rho H')
      ((transportPowerSeriesUnits rho u : k⟦X⟧) : k⸨X⸩) =
      correctionValue Psi (transportLaurent rho H')
        (transportLaurent rho ((u : k'⟦X⟧) : k'⸨X⸩)) := by
    exact congrArg (fun x => correctionValue Psi (transportLaurent rho H') x)
      hcoe.symm
  exact harg.trans hval

theorem truncatedCorrectionCharacter_transport
    (rho : k' ≃+* k) (Psi : AddChar k ℂˣ) (Psi' : AddChar k' ℂˣ)
    (hPsi : ∀ z : k', Psi (rho z) = Psi' z)
    (H : k⸨X⸩) (H' : k'⸨X⸩) (n : ℕ)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (hH' : H' ≠ 0) (hHord' : H'.order = -(n : ℤ))
    (hHtransport : transportLaurent rho H' = H) :
    ∀ q : TruncatedPowerSeriesUnits k' (n + 1),
      truncatedCorrectionCharacter Psi H n hH hHord
          (transportTruncatedUnits rho (n + 1) q) =
        truncatedCorrectionCharacter Psi' H' n hH' hHord' q := by
  intro q
  obtain ⟨u, rfl⟩ :=
    QuotientGroup.mk'_surjective (truncatedUnitKernel k' (n + 1)) q
  rw [transportTruncatedUnits_mk, truncatedCorrectionCharacter_mk,
    truncatedCorrectionCharacter_mk]
  have hformal := powerSeriesCorrectionCharacter_transport
    rho Psi Psi' hPsi H' u
  simpa [hHtransport] using hformal

end GL3LLC.StrictKappaTransportCompatibility
