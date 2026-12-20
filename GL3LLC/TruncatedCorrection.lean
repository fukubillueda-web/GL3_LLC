import GL3LLC.CorrectionCharacter
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Truncated formal correction character

This file descends the Laurent-series residue prescription of Section 13 to
finite truncated power-series units.  This is the algebraic finite-precision
object that is later transported, via the classical Teichmueller-coordinate
description of a complete DVR, to the actual principal-unit quotient.
-/

open scoped LaurentSeries PowerSeries BigOperators
open HahnSeries

namespace GL3LLC.TruncatedCorrection

open GL3LLC.CorrectionCharacter

/-- Restriction of the formal correction character from Laurent-series units
to power-series units. -/
noncomputable def powerSeriesCorrectionCharacter
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) :
    (k⟦X⟧)ˣ →* ℂˣ :=
  (formalCorrectionCharacter Psi H).comp
    (Units.map (algebraMap k⟦X⟧ k⸨X⸩))

@[simp] theorem powerSeriesCorrectionCharacter_apply
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) (u : (k⟦X⟧)ˣ) :
    powerSeriesCorrectionCharacter Psi H u =
      correctionValue Psi H ((u : k⟦X⟧) : k⸨X⸩) := rfl

/-- Divisibility by `U^N` in the power-series ring forces Laurent order at
least `N`. -/
theorem coe_powerSeries_order_ge_of_X_pow_dvd
    {k : Type*} [Field k] {N : ℕ} {t : k⟦X⟧}
    (ht : t ≠ 0) (hdiv : (PowerSeries.X : k⟦X⟧) ^ N ∣ t) :
    (N : ℤ) ≤ ((t : k⸨X⸩).order) := by
  have htL : (t : k⸨X⸩) ≠ 0 := by
    simpa using (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)).ne ht
  rw [HahnSeries.le_order_iff_forall htL]
  intro j hj
  have hcoeff := (PowerSeries.X_pow_dvd_iff.mp hdiv)
  by_cases hjneg : j < 0
  · simp [PowerSeries.coeff_coe, hjneg]
  · have hj0 : 0 ≤ j := le_of_not_gt hjneg
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    simpa [PowerSeries.coeff_coe] using hcoeff q (by omega)

/-- If the residue coefficient has pole `n`, the power-series correction
character is trivial on a unit congruent to one modulo `U^(n+1)`. -/
theorem powerSeriesCorrectionCharacter_eq_one_of_X_succ_pow_dvd
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) (n : ℕ)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : (k⟦X⟧)ˣ)
    (hdiv : (PowerSeries.X : k⟦X⟧) ^ (n + 1) ∣ (u : k⟦X⟧) - 1) :
    powerSeriesCorrectionCharacter Psi H u = 1 := by
  let tP : k⟦X⟧ := (u : k⟦X⟧) - 1
  let tL : k⸨X⸩ := (tP : k⸨X⸩)
  have huL : (((u : k⟦X⟧) : k⸨X⸩)) = 1 + tL := by
    dsimp [tL, tP]
    simp
  rw [powerSeriesCorrectionCharacter_apply, huL]
  by_cases ht0 : tP = 0
  · have htL0 : tL = 0 := by simp [tL, ht0]
    rw [htL0]
    simpa using correctionValue_one Psi H
  · have hord : ((n + 1 : ℕ) : ℤ) ≤ tL.order := by
      dsimp [tL]
      exact coe_powerSeries_order_ge_of_X_pow_dvd ht0 hdiv
    have hgt : (n : ℤ) < tL.order := by
      omega
    exact correctionValue_one_add_eq_one_of_order_gt
      Psi H tL (n : ℤ) (by omega) hH hHord hgt

open GL3LLC.CorrectionCharacter
open GL3LLC.TruncatedCorrection

noncomputable def truncationIdeal
    (k : Type*) [Field k] (N : ℕ) : Ideal k⟦X⟧ :=
  Ideal.span {(PowerSeries.X : k⟦X⟧) ^ N}

noncomputable def truncationUnitsMap
    (k : Type*) [Field k] (N : ℕ) :
    (k⟦X⟧)ˣ →*
      (k⟦X⟧ ⧸ truncationIdeal k N)ˣ :=
  Units.map (Ideal.Quotient.mk (truncationIdeal k N)).toMonoidHom

noncomputable def truncatedUnitKernel
    (k : Type*) [Field k] (N : ℕ) : Subgroup (k⟦X⟧)ˣ :=
  (truncationUnitsMap k N).ker

noncomputable abbrev TruncatedPowerSeriesUnits
    (k : Type*) [Field k] (N : ℕ) :=
  (k⟦X⟧)ˣ ⧸ truncatedUnitKernel k N

theorem mem_truncatedUnitKernel_iff_X_pow_dvd
    {k : Type*} [Field k] (N : ℕ) (u : (k⟦X⟧)ˣ) :
    u ∈ truncatedUnitKernel k N ↔
      (PowerSeries.X : k⟦X⟧) ^ N ∣ (u : k⟦X⟧) - 1 := by
  rw [truncatedUnitKernel, MonoidHom.mem_ker]
  constructor
  · intro hu
    have hval := congrArg Units.val hu
    change Ideal.Quotient.mk (truncationIdeal k N) (u : k⟦X⟧) = 1 at hval
    have hmem :
        (u : k⟦X⟧) - 1 ∈ truncationIdeal k N :=
      (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp hval
    exact (Ideal.mem_span_singleton.mp hmem)
  · intro hdiv
    apply Units.ext
    change Ideal.Quotient.mk (truncationIdeal k N) (u : k⟦X⟧) = 1
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr
      (Ideal.mem_span_singleton.mpr hdiv)

theorem truncatedUnitKernel_le_correctionKernel
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) (n : ℕ)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) :
    truncatedUnitKernel k (n + 1) ≤
      (powerSeriesCorrectionCharacter Psi H).ker := by
  intro u hu
  rw [MonoidHom.mem_ker]
  apply powerSeriesCorrectionCharacter_eq_one_of_X_succ_pow_dvd
    Psi H n hH hHord u
  exact (mem_truncatedUnitKernel_iff_X_pow_dvd (n + 1) u).mp hu

noncomputable def truncatedCorrectionCharacter
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) (n : ℕ)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) :
    TruncatedPowerSeriesUnits k (n + 1) →* ℂˣ :=
  QuotientGroup.lift (truncatedUnitKernel k (n + 1))
    (powerSeriesCorrectionCharacter Psi H)
    (truncatedUnitKernel_le_correctionKernel Psi H n hH hHord)

@[simp] theorem truncatedCorrectionCharacter_mk
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) (n : ℕ)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (u : (k⟦X⟧)ˣ) :
    truncatedCorrectionCharacter Psi H n hH hHord
        (QuotientGroup.mk' (truncatedUnitKernel k (n + 1)) u) =
      powerSeriesCorrectionCharacter Psi H u := by
  rfl

open GL3LLC.CorrectionCharacter
open GL3LLC.TruncatedCorrection

theorem principalPowerSeries_isUnit
    {k : Type*} [Field k] (n : ℕ) (z : k) (hn : 0 < n) :
    IsUnit (1 + PowerSeries.monomial n z : k⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hconst :
      PowerSeries.constantCoeff (PowerSeries.monomial n z) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_monomial, if_neg (Nat.ne_of_lt hn)]
  simp [hconst]

noncomputable def principalPowerSeriesUnit
    {k : Type*} [Field k] (n : ℕ) (z : k) (hn : 0 < n) :
    (k⟦X⟧)ˣ :=
  (principalPowerSeries_isUnit n z hn).unit

@[simp] theorem principalPowerSeriesUnit_val
    {k : Type*} [Field k] (n : ℕ) (z : k) (hn : 0 < n) :
    (principalPowerSeriesUnit n z hn : k⟦X⟧) =
      1 + PowerSeries.monomial n z := by
  exact IsUnit.unit_spec (principalPowerSeries_isUnit n z hn)

theorem coe_principalPowerSeriesUnit
    {k : Type*} [Field k] (n : ℕ) (z : k) (hn : 0 < n) :
    (((principalPowerSeriesUnit n z hn : k⟦X⟧) : k⸨X⸩)) =
      principalUnit (n : ℤ) z := by
  rw [principalPowerSeriesUnit_val]
  ext j
  simp [principalUnit, PowerSeries.coeff_coe, PowerSeries.coeff_monomial,
    HahnSeries.coeff_single]
  by_cases hj : j < 0
  · have hjne : j ≠ (n : ℤ) := by omega
    simp [hj, HahnSeries.coeff_single, hjne]
  · have hj0 : 0 ≤ j := le_of_not_gt hj
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    have hnonneg : ¬ ((q : ℤ) < 0) := by omega
    simp [PowerSeries.coeff_coe, PowerSeries.coeff_monomial,
      HahnSeries.coeff_single, hnonneg]

theorem truncatedCorrectionCharacter_principal
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) (n : ℕ) (hn : 0 < n)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ)) (z : k) :
    truncatedCorrectionCharacter Psi H n hH hHord
        (QuotientGroup.mk' (truncatedUnitKernel k (n + 1))
          (principalPowerSeriesUnit n z hn)) =
      correctionValue Psi H (principalUnit (n : ℤ) z) := by
  rw [truncatedCorrectionCharacter_mk, powerSeriesCorrectionCharacter_apply,
    coe_principalPowerSeriesUnit]

theorem truncatedCorrectionCharacter_ne_one_of_principal
    {k : Type*} [Field k]
    (Psi : AddChar k ℂˣ) (H : k⸨X⸩) (n : ℕ) (hn : 0 < n)
    (hH : H ≠ 0) (hHord : H.order = -(n : ℤ))
    (z : k) (hz : correctionValue Psi H (principalUnit (n : ℤ) z) ≠ 1) :
    truncatedCorrectionCharacter Psi H n hH hHord ≠ 1 := by
  intro hchar
  have hval := DFunLike.congr_fun hchar
    (QuotientGroup.mk' (truncatedUnitKernel k (n + 1))
      (principalPowerSeriesUnit n z hn))
  rw [truncatedCorrectionCharacter_principal Psi H n hn hH hHord z] at hval
  simp at hval
  exact hz hval

/-- The truncation ideal is proper at positive precision. -/
theorem truncationIdeal_ne_top
    (k : Type*) [Field k] (N : ℕ) (hN : 0 < N) :
    truncationIdeal k N ≠ ⊤ := by
  intro htop
  have hmem : (1 : k⟦X⟧) ∈ truncationIdeal k N := by
    rw [htop]
    trivial
  have hdiv : (PowerSeries.X : k⟦X⟧) ^ N ∣ (1 : k⟦X⟧) :=
    Ideal.mem_span_singleton.mp hmem
  have hc := PowerSeries.X_pow_dvd_iff.mp hdiv 0 (by omega)
  have hzero : (1 : k) = 0 := by simpa using hc
  exact one_ne_zero hzero

/-- Units map from the full power-series ring to its finite truncation. -/
noncomputable def quotientUnitsMap
    (k : Type*) [Field k] (N : ℕ) :
    (k⟦X⟧)ˣ →* (k⟦X⟧ ⧸ truncationIdeal k N)ˣ :=
  Units.map (Ideal.Quotient.mk (truncationIdeal k N)).toMonoidHom

/-- At positive precision every unit of the truncated power-series ring lifts
to a power-series unit. -/
theorem quotientUnitsMap_surjective
    (k : Type*) [Field k] (N : ℕ) (hN : 0 < N) :
    Function.Surjective (quotientUnitsMap k N) := by
  let q := Ideal.Quotient.mk (truncationIdeal k N)
  letI : Nontrivial (k⟦X⟧ ⧸ truncationIdeal k N) :=
    Ideal.Quotient.nontrivial_iff.mpr (truncationIdeal_ne_top k N hN)
  have hlocal : IsLocalHom q :=
    Function.Surjective.isLocalHom q Ideal.Quotient.mk_surjective
  exact IsLocalRing.surjective_units_map_of_local_ringHom
    q Ideal.Quotient.mk_surjective hlocal

/-- Concrete first-isomorphism-theorem identification of the abstract
truncated unit quotient with the units of the truncated ring. -/
noncomputable def truncatedUnitsEquivQuotientUnits
    (k : Type*) [Field k] (N : ℕ) (hN : 0 < N) :
    TruncatedPowerSeriesUnits k N ≃*
      (k⟦X⟧ ⧸ truncationIdeal k N)ˣ :=
  QuotientGroup.quotientKerEquivOfSurjective
    (quotientUnitsMap k N)
    (quotientUnitsMap_surjective k N hN)

end GL3LLC.TruncatedCorrection
