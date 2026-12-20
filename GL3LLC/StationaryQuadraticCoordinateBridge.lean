import GL3LLC.StationaryMonomialEvaluation

open LanglandsFirstMainLemma
open scoped BigOperators LaurentSeries PowerSeries
open HahnSeries

namespace GL3LLC.StationaryQuadraticCoordinateBridge

open GL3LLC.LaurentSupport
open GL3LLC.LocalCorrectionCharacter
open GL3LLC.StationaryFieldFormalEvaluation
open GL3LLC.StationaryCorrection
open GL3LLC.TruncatedCorrection

/-! The two elementary formal lemmas below isolate the scaling used in the
normalized-cubic stationary phase.  They do not mention a local field. -/

theorem scaledLaurentPowerSeries_isUnit_of_order_eq
    {k : Type*} [Field k]
    (M : ℕ) (Y : k⸨X⸩) (hY0 : Y ≠ 0)
    (hYord : Y.order = -((M : ℕ) : ℤ)) :
    IsUnit (scaledLaurentPowerSeries M Y) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [coeff_scaledLaurentPowerSeries]
  have hcoeff := HahnSeries.coeff_order_ne_zero hY0
  simpa [hYord] using hcoeff

theorem two_mul_scaledLaurentPowerSeries_isUnit_of_order_eq
    {k : Type*} [Field k] [CharP k 3]
    (M : ℕ) (Y : k⸨X⸩) (hY0 : Y ≠ 0)
    (hYord : Y.order = -((M : ℕ) : ℤ)) :
    IsUnit (PowerSeries.C (2 : k) * scaledLaurentPowerSeries M Y) := by
  apply IsUnit.mul
  · have htwo : (2 : k) ≠ 0 := by
      have hthree : (3 : k) = 0 := CharP.cast_eq_zero k 3
      have hsplit : (3 : k) = (2 : k) + 1 := by norm_num
      intro htwo
      rw [hsplit, htwo, zero_add] at hthree
      exact one_ne_zero hthree
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa using (isUnit_iff_ne_zero.mpr htwo : IsUnit (2 : k))
  · exact scaledLaurentPowerSeries_isUnit_of_order_eq M Y hY0 hYord

theorem coe_nonnegativePart_eq_of_no_negative_coeff
    {k : Type*} [Field k] (f : k⸨X⸩)
    (hf : ∀ n : ℤ, n < 0 → f.coeff n = 0) :
    ((nonnegativePart f : PowerSeries k) : k⸨X⸩) = f := by
  have htrunc : HahnSeries.truncLT 0 f = 0 := by
    ext n
    rw [HahnSeries.coeff_truncLT]
    split_ifs with hn
    · exact hf n hn
    · rfl
  have hdecomp := trunc_add_nonnegative f
  rw [htrunc, zero_add] at hdecomp
  exact hdecomp

theorem coe_scaledLaurentPowerSeries
    {k : Type*} [Field k] (M : ℕ) (Y : k⸨X⸩)
    (hY : -((M : ℕ) : ℤ) ≤ Y.order) :
    ((scaledLaurentPowerSeries M Y : PowerSeries k) : k⸨X⸩) =
      HahnSeries.single (M : ℤ) 1 * Y := by
  apply coe_nonnegativePart_eq_of_no_negative_coeff
  intro n hn
  rw [HahnSeries.coeff_single_mul]
  rw [one_mul]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  omega

set_option maxHeartbeats 2000000 in
theorem scaled_quadratic_denominator_identity
    {k : Type*} [Field k] [CharP k 3]
    (w d R S s : ℕ)
    (hs : s + 2 * (w + d) = w + R + S)
    (Q P : k⸨X⸩)
    (hP0 : P ≠ 0)
    (hQ : -((w + d : ℕ) : ℤ) ≤ Q.order)
    (hP : -((S : ℕ) : ℤ) ≤ P.order)
    (hY : -((w + R : ℕ) : ℤ) ≤
      (-(Q ^ 2 / ((2 : k⸨X⸩) * P))).order) :
    scaledLaurentPowerSeries (w + R)
          (-(Q ^ 2 / ((2 : k⸨X⸩) * P))) *
        (PowerSeries.C (2 : k) * scaledLaurentPowerSeries S P) =
      -((PowerSeries.X : PowerSeries k) ^ s *
        scaledLaurentPowerSeries (w + d) Q ^ 2) := by
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
  simp only [map_mul, map_neg, map_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X_pow]
  rw [coe_scaledLaurentPowerSeries (w + R)
      (-(Q ^ 2 / ((2 : k⸨X⸩) * P))) hY]
  rw [coe_scaledLaurentPowerSeries S P hP]
  rw [coe_scaledLaurentPowerSeries (w + d) Q hQ]
  rw [mul_pow]
  simp only [HahnSeries.C_apply]
  field_simp [hP0]
  simp only [HahnSeries.single_pow, HahnSeries.single_mul_single, mul_one]
  have htwo : (2 : k) ≠ 0 := by
    have hthree : (3 : k) = 0 := CharP.cast_eq_zero k 3
    intro htwo
    have hsplit : (3 : k) = (2 : k) + 1 := by norm_num
    rw [hsplit, htwo, zero_add] at hthree
    exact one_ne_zero hthree
  have hscalar : ((2 : k⸨X⸩)⁻¹) =
      HahnSeries.single (0 : ℤ) ((2 : k)⁻¹) := by
    have htwo_series : (2 : k⸨X⸩) =
        HahnSeries.single (0 : ℤ) (2 : k) := by
      exact (HahnSeries.single_zero_natCast (Γ := ℤ) (R := k) 2).symm
    rw [htwo_series, HahnSeries.inv_single]
    simp
  rw [div_eq_mul_inv, hscalar, ← map_pow, HahnSeries.ofPowerSeries_X_pow]
  simp only [one_pow]
  change
    -((HahnSeries.single ((w + R : ℕ) : ℤ) (1 : k) * Q ^ 2 *
        HahnSeries.single (0 : ℤ) (2 : k) *
          HahnSeries.single (S : ℤ) (1 : k) *
          HahnSeries.single (0 : ℤ) ((2 : k)⁻¹))) =
      -(Q ^ 2 * HahnSeries.single (s : ℤ) (1 : k) *
        HahnSeries.single (2 • ((w + d : ℕ) : ℤ)) (1 : k))
  calc
    -((HahnSeries.single ((w + R : ℕ) : ℤ) (1 : k) * Q ^ 2 *
        HahnSeries.single (0 : ℤ) (2 : k) *
          HahnSeries.single (S : ℤ) (1 : k) *
          HahnSeries.single (0 : ℤ) ((2 : k)⁻¹))) =
        -(Q ^ 2 * HahnSeries.single (((w + R : ℕ) : ℤ) + S) (1 : k)) := by
      calc
        -((HahnSeries.single ((w + R : ℕ) : ℤ) (1 : k) * Q ^ 2 *
            HahnSeries.single (0 : ℤ) (2 : k) *
              HahnSeries.single (S : ℤ) (1 : k) *
              HahnSeries.single (0 : ℤ) ((2 : k)⁻¹))) =
            -(Q ^ 2 *
              ((HahnSeries.single ((w + R : ℕ) : ℤ) (1 : k) *
                HahnSeries.single (0 : ℤ) (2 : k)) *
                (HahnSeries.single (S : ℤ) (1 : k) *
                  HahnSeries.single (0 : ℤ) ((2 : k)⁻¹)))) := by ring
        _ = -(Q ^ 2 *
              (HahnSeries.single ((w + R : ℕ) : ℤ) (2 : k) *
                HahnSeries.single (S : ℤ) ((2 : k)⁻¹))) := by
          rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single]
          simp only [add_zero, one_mul]
        _ = -(Q ^ 2 * HahnSeries.single (((w + R : ℕ) : ℤ) + S) (1 : k)) := by
          rw [HahnSeries.single_mul_single]
          simp [htwo]
    _ = -(Q ^ 2 * HahnSeries.single ((s + 2 * (w + d) : ℕ) : ℤ) (1 : k)) := by
      rw [hs]
      simp
    _ = -(Q ^ 2 * HahnSeries.single (((w + d : ℕ) : ℤ) * 2 + s) (1 : k)) := by
      congr 2
      push_cast
      ring
    _ = -(Q ^ 2 *
        (HahnSeries.single (s : ℤ) (1 : k) *
          HahnSeries.single (((w + d : ℕ) : ℤ) * 2) (1 : k))) := by
      simp [HahnSeries.single_mul_single, add_comm]
    _ = -(Q ^ 2 * HahnSeries.single (s : ℤ) (1 : k) *
        HahnSeries.single (2 • ((w + d : ℕ) : ℤ)) (1 : k)) := by
      have hz : ((w + d : ℕ) : ℤ) * 2 =
          2 • ((w + d : ℕ) : ℤ) := by
        simp [two_smul, mul_comm]
      rw [hz]
      ring

set_option maxHeartbeats 2000000 in
theorem shifted_square_truncation_quotient
    {k : Type*} [Field k]
    (N R s : ℕ) (hN : 0 < N) (hshift : R + 1 ≤ s + N)
    (q : PowerSeries k) :
    let p : Polynomial k := PowerSeries.trunc N q
    Ideal.Quotient.mk (truncationIdeal k (R + 1))
        ((PowerSeries.X : PowerSeries k) ^ s * q ^ 2) =
      Ideal.Quotient.mk (truncationIdeal k (R + 1))
        ((PowerSeries.X : PowerSeries k) ^ s *
          (p : PowerSeries k) ^ 2) := by
  dsimp only
  let p : Polynomial k := PowerSeries.trunc N q
  have htrunc :
      q - (p : PowerSeries k) ∈
        Ideal.span {(PowerSeries.X : PowerSeries k) ^ N} := by
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1
      (powerSeries_quotient_eq_trunc_general k N hN q)
  rw [Ideal.mem_span_singleton] at htrunc
  obtain ⟨r, hr⟩ := htrunc
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
  change
    (PowerSeries.X : PowerSeries k) ^ s * q ^ 2 -
        (PowerSeries.X : PowerSeries k) ^ s *
          (p : PowerSeries k) ^ 2 ∈
      Ideal.span {(PowerSeries.X : PowerSeries k) ^ (R + 1)}
  rw [Ideal.mem_span_singleton]
  refine ⟨(PowerSeries.X : PowerSeries k) ^
      (s + N - (R + 1)) * r * (q + (p : PowerSeries k)), ?_⟩
  have hexp : (R + 1) + (s + N - (R + 1)) = s + N :=
    Nat.add_sub_of_le hshift
  calc
    (PowerSeries.X : PowerSeries k) ^ s * q ^ 2 -
        (PowerSeries.X : PowerSeries k) ^ s * (p : PowerSeries k) ^ 2 =
      (PowerSeries.X : PowerSeries k) ^ s * (q - (p : PowerSeries k)) *
        (q + (p : PowerSeries k)) := by ring
    _ = (PowerSeries.X : PowerSeries k) ^ s *
        ((PowerSeries.X : PowerSeries k) ^ N * r) *
          (q + (p : PowerSeries k)) := by rw [hr]
    _ = (PowerSeries.X : PowerSeries k) ^ (s + N) * r *
          (q + (p : PowerSeries k)) := by
      rw [_root_.pow_add]
      ring
    _ = (PowerSeries.X : PowerSeries k) ^ (R + 1) *
          ((PowerSeries.X : PowerSeries k) ^ (s + N - (R + 1)) * r *
            (q + (p : PowerSeries k))) := by
      have hpow :
          (PowerSeries.X : PowerSeries k) ^ (s + N) =
            (PowerSeries.X : PowerSeries k) ^ (R + 1) *
              (PowerSeries.X : PowerSeries k) ^ (s + N - (R + 1)) := by
        rw [← _root_.pow_add, hexp]
      rw [hpow]
      ring

/-! We select the field denominator from its formal unit coordinate.  This is
the promised concrete construction of `xnu`; no quotient equality involving
the quadratic numerator is used in the selection. -/

noncomputable def phaseDenominatorRingUnit
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (den : PowerSeries (ResidueField E)) (hden : IsUnit den) :
    (ringOfIntegers E)ˣ := by
  let q : (PowerSeries (ResidueField E))ˣ := hden.unit
  let EU := truncatedUnitsEquivQuotientUnits
    (ResidueField E) (R + 1) (by omega)
  let x : TruncatedPowerSeriesUnits (ResidueField E) (R + 1) :=
    EU.symm (quotientUnitsMap (ResidueField E) (R + 1) q)
  exact Classical.choose
    (ringUnitToTruncatedFormal_surjective
      E (3 * e) (by omega) h3 (R + 1) (by omega) (by omega)
        pi hpi x)

theorem phaseDenominatorRingUnit_spec
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (den : PowerSeries (ResidueField E)) (hden : IsUnit den) :
    let q : (PowerSeries (ResidueField E))ˣ := hden.unit
    let EU := truncatedUnitsEquivQuotientUnits
      (ResidueField E) (R + 1) (by omega)
    let x : TruncatedPowerSeriesUnits (ResidueField E) (R + 1) :=
      EU.symm (quotientUnitsMap (ResidueField E) (R + 1) q)
    ringUnitToTruncatedFormal
        E (3 * e) (by omega) h3 (R + 1) (by omega) (by omega) pi hpi
        (phaseDenominatorRingUnit E e he h3 R hprec pi hpi den hden) = x := by
  dsimp only
  exact Classical.choose_spec
    (ringUnitToTruncatedFormal_surjective
      E (3 * e) (by omega) h3 (R + 1) (by omega) (by omega)
        pi hpi
        ((truncatedUnitsEquivQuotientUnits
          (ResidueField E) (R + 1) (by omega)).symm
          (quotientUnitsMap (ResidueField E) (R + 1) hden.unit)))

theorem phaseDenominatorRingUnit_coordinate
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (den : PowerSeries (ResidueField E)) (hden : IsUnit den) :
    truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
        (by omega) (by omega) pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1))
          (phaseDenominatorRingUnit E e he h3 R hprec pi hpi den hden :
            ringOfIntegers E)) =
      Ideal.Quotient.mk (truncationIdeal (ResidueField E) (R + 1)) den := by
  let q : (PowerSeries (ResidueField E))ˣ := hden.unit
  let EU := truncatedUnitsEquivQuotientUnits
    (ResidueField E) (R + 1) (by omega)
  let x : TruncatedPowerSeriesUnits (ResidueField E) (R + 1) :=
    EU.symm (quotientUnitsMap (ResidueField E) (R + 1) q)
  have hu := phaseDenominatorRingUnit_spec
    E e he h3 R hprec pi hpi den hden
  have hx := congrArg EU hu
  dsimp [EU, x, ringUnitToTruncatedFormal] at hx
  rw [MulEquiv.apply_symm_apply] at hx
  have hxval := congrArg Units.val hx
  simpa [q, quotientUnitsMap, IsUnit.unit_spec hden] using hxval

noncomputable def concreteStationaryXnu
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (R S : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (den : PowerSeries (ResidueField E)) (hden : IsUnit den) : E :=
  ((phaseDenominatorRingUnit E e he h3 R hprec pi hpi den hden :
      ringOfIntegers E) : E) /
    ((2 : E) * (pi : E) ^ S)

noncomputable def selectedQuadraticPhaseIntegral
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w d j R S s : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Q : (ResidueField E)⸨X⸩)
    (den : PowerSeries (ResidueField E)) (hden : IsUnit den) :
    ringOfIntegers E := by
  let N := d - j + 1
  let pQ : Polynomial (ResidueField E) :=
    PowerSeries.trunc N (scaledLaurentPowerSeries (w + d) Q)
  let u : (ringOfIntegers E)ˣ :=
    phaseDenominatorRingUnit E e he h3 R hprec pi hpi den hden
  let uinv : ringOfIntegers E := (u⁻¹).val
  exact -(ringPolynomialOfPolynomial E (R + 1) pi pQ) ^ 2 * pi ^ s * uinv

theorem selectedQuadraticPhaseIntegral_field_identity
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w d j R S s : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hs : s + 2 * (w + d) = w + R + S)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Q : (ResidueField E)⸨X⸩)
    (den : PowerSeries (ResidueField E)) (hden : IsUnit den) :
    ((selectedQuadraticPhaseIntegral E e he h3 w d j R S s hprec
        pi hpi Q den hden : ringOfIntegers E) : E) =
      (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
          ((2 : E) * concreteStationaryXnu E e he h3 R S hprec
            pi hpi den hden))) *
        (pi : E) ^ (w + R) := by
  have hpi0 : (pi : E) ≠ 0 := hpi.ne_zero
  have htwo : (2 : E) ≠ 0 := by norm_num
  have hu :
      (((phaseDenominatorRingUnit E e he h3 R hprec pi hpi den hden :
          ringOfIntegers E) : E)) ≠ 0 := by
    exact_mod_cast (phaseDenominatorRingUnit E e he h3 R hprec pi hpi den hden).ne_zero
  let v : (ringOfIntegers E)ˣ :=
    phaseDenominatorRingUnit E e he h3 R hprec pi hpi den hden
  have hunitcancel :
      (((v⁻¹ : (ringOfIntegers E)ˣ) : ringOfIntegers E) : E) *
          ((v : ringOfIntegers E) : E) = 1 := by
    exact_mod_cast Units.inv_mul v
  dsimp [v] at hunitcancel
  dsimp [selectedQuadraticPhaseIntegral, selectedQFieldAtRadius,
    concreteStationaryXnu]
  field_simp [hpi0, htwo, hu]
  ring_nf
  simp only [mul_assoc]
  rw [hunitcancel]
  simp only [mul_one]
  rw [← _root_.pow_add, ← _root_.pow_add]
  have hexp : w * 2 + (d * 2 + s) = R + (w + S) := by
    omega
  rw [hexp]
  ring

set_option maxHeartbeats 3000000 in
theorem selectedQFieldAtRadius_quadratic_coordinate_generic
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [CharP (ResidueField E) 3]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w d j R S s : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hR : d - j ≤ R)
    (hs : s + 2 * (w + d) = w + R + S)
    (hj : j + w + d ≤ S)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (Q P : (ResidueField E)⸨X⸩)
    (hP0 : P ≠ 0)
    (hPord : P.order = -((S : ℕ) : ℤ))
    (hQord : -((w + d : ℕ) : ℤ) ≤ Q.order)
    (hYord : -((w + R : ℕ) : ℤ) ≤
      (-(Q ^ 2 / ((2 : (ResidueField E)⸨X⸩) * P))).order) :
    let den : PowerSeries (ResidueField E) :=
      PowerSeries.C (2 : ResidueField E) * scaledLaurentPowerSeries S P
    let hden : IsUnit den :=
      two_mul_scaledLaurentPowerSeries_isUnit_of_order_eq S P hP0 hPord
    truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
        (by omega) (by omega) pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1))
          (selectedQuadraticPhaseIntegral E e he h3 w d j R S s hprec
            pi hpi Q den hden)) =
      Ideal.Quotient.mk
        (truncationIdeal (ResidueField E) (R + 1))
        (scaledLaurentPowerSeries (w + R)
          (-(Q ^ 2 / ((2 : (ResidueField E)⸨X⸩) * P)))) := by
  dsimp only
  let N := d - j + 1
  let qPS := scaledLaurentPowerSeries (w + d) Q
  let pQ : Polynomial (ResidueField E) := PowerSeries.trunc N qPS
  let xPS := scaledLaurentPowerSeries S P
  let yPS := scaledLaurentPowerSeries (w + R)
    (-(Q ^ 2 / ((2 : (ResidueField E)⸨X⸩) * P)))
  let den : PowerSeries (ResidueField E) :=
    PowerSeries.C (2 : ResidueField E) * xPS
  have hden : IsUnit den := by
    dsimp [den, xPS]
    exact two_mul_scaledLaurentPowerSeries_isUnit_of_order_eq
      S P hP0 hPord
  let u : (ringOfIntegers E)ˣ :=
    phaseDenominatorRingUnit E e he h3 R hprec pi hpi den hden
  let q0 : ringOfIntegers E :=
    ringPolynomialOfPolynomial E (R + 1) pi pQ
  let I := IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1)
  let J := truncationIdeal (ResidueField E) (R + 1)
  let T := truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
    (by omega) (by omega) pi hpi
  have hN : N ≤ R + 1 := by dsimp [N]; omega
  have hNpos : 0 < N := by dsimp [N]; omega
  have hpQ : pQ.natDegree < R + 1 := by
    have hlt : pQ.natDegree < N := by
      dsimp [pQ]
      have hEq : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
      simpa [hEq] using PowerSeries.natDegree_trunc_lt qPS (N - 1)
    exact lt_of_lt_of_le hlt hN
  have hcoordQ :
      T (Ideal.Quotient.mk I q0) =
        Ideal.Quotient.mk J (pQ : PowerSeries (ResidueField E)) := by
    simpa [I, J, T, q0] using
      truncatedDVREquiv_ringPolynomialOfPolynomial
        E (3 * e) (by omega) h3 (R + 1) (by omega) (by omega)
          pi hpi pQ hpQ
  have hcoordU :
      T (Ideal.Quotient.mk I (u : ringOfIntegers E)) =
        Ideal.Quotient.mk J den := by
    simpa [I, J, T, u] using phaseDenominatorRingUnit_coordinate
      E e he h3 R hprec pi hpi den hden
  let uI : ((ringOfIntegers E) ⧸ I)ˣ :=
    Units.map (Ideal.Quotient.mk I).toMonoidHom u
  let denJ : (PowerSeries (ResidueField E) ⧸ J)ˣ :=
    Units.map (Ideal.Quotient.mk J).toMonoidHom hden.unit
  have hunit : Units.map T.toMonoidHom uI = denJ := by
    apply Units.ext
    simpa [uI, denJ] using hcoordU
  have hcoordUinv :
      T (Ideal.Quotient.mk I ((u⁻¹ : (ringOfIntegers E)ˣ) :
          ringOfIntegers E)) =
        ((denJ⁻¹ : (PowerSeries (ResidueField E) ⧸ J)ˣ) :
          PowerSeries (ResidueField E) ⧸ J) := by
    have hinv := congrArg Inv.inv hunit
    have hval := congrArg Units.val hinv
    simpa [uI] using hval
  have hformalPS : yPS * den = -((PowerSeries.X : PowerSeries
      (ResidueField E)) ^ s * qPS ^ 2) := by
    dsimp [yPS, den, xPS, qPS]
    exact scaled_quadratic_denominator_identity
      w d R S s hs Q P hP0 hQord (by rw [hPord]) hYord
  have hformal :
      Ideal.Quotient.mk J yPS * Ideal.Quotient.mk J den =
        -(Ideal.Quotient.mk J
          ((PowerSeries.X : PowerSeries (ResidueField E)) ^ s * qPS ^ 2)) := by
    simpa only [map_mul, map_neg] using
      congrArg (Ideal.Quotient.mk J) hformalPS
  have htrunc :
      Ideal.Quotient.mk J
          ((PowerSeries.X : PowerSeries (ResidueField E)) ^ s * qPS ^ 2) =
        Ideal.Quotient.mk J
          ((PowerSeries.X : PowerSeries (ResidueField E)) ^ s *
            (pQ : PowerSeries (ResidueField E)) ^ 2) := by
    simpa [J, N, pQ] using shifted_square_truncation_quotient
      N R s hNpos (by dsimp [N]; omega) qPS
  have htarget :
      Ideal.Quotient.mk J yPS =
        -(Ideal.Quotient.mk J (pQ : PowerSeries (ResidueField E))) ^ 2 *
          (Ideal.Quotient.mk J (PowerSeries.X : PowerSeries (ResidueField E))) ^ s *
          ((denJ⁻¹ : (PowerSeries (ResidueField E) ⧸ J)ˣ) :
            PowerSeries (ResidueField E) ⧸ J) := by
    have hdenJval :
        (denJ : PowerSeries (ResidueField E) ⧸ J) =
          Ideal.Quotient.mk J den := by
      simp [denJ, IsUnit.unit_spec hden]
    apply (Units.isUnit denJ).mul_right_cancel
    calc
      Ideal.Quotient.mk J yPS *
          (denJ : PowerSeries (ResidueField E) ⧸ J) =
          Ideal.Quotient.mk J yPS * Ideal.Quotient.mk J den := by
            rw [hdenJval]
      _ = -(Ideal.Quotient.mk J
          ((PowerSeries.X : PowerSeries (ResidueField E)) ^ s * qPS ^ 2)) := hformal
      _ = -(Ideal.Quotient.mk J
          ((PowerSeries.X : PowerSeries (ResidueField E)) ^ s *
            (pQ : PowerSeries (ResidueField E)) ^ 2)) := by rw [htrunc]
      _ = -(Ideal.Quotient.mk J (pQ : PowerSeries (ResidueField E))) ^ 2 *
          (Ideal.Quotient.mk J (PowerSeries.X : PowerSeries (ResidueField E))) ^ s *
          ((denJ⁻¹ : (PowerSeries (ResidueField E) ⧸ J)ˣ) :
            PowerSeries (ResidueField E) ⧸ J) *
          (denJ : PowerSeries (ResidueField E) ⧸ J) := by
            rw [map_mul, map_pow, map_pow]
            simp
            ring
      _ = -(Ideal.Quotient.mk J (pQ : PowerSeries (ResidueField E))) ^ 2 *
          (Ideal.Quotient.mk J (PowerSeries.X : PowerSeries (ResidueField E))) ^ s *
          ((denJ⁻¹ : (PowerSeries (ResidueField E) ⧸ J)ˣ) :
            PowerSeries (ResidueField E) ⧸ J) *
          Ideal.Quotient.mk J den := by rw [hdenJval]
  dsimp [selectedQuadraticPhaseIntegral, q0, u, pQ]
  change
    T (Ideal.Quotient.mk I
      (-(q0 ^ 2) * pi ^ s * (u⁻¹ : (ringOfIntegers E)ˣ))) =
      Ideal.Quotient.mk J yPS
  simp only [map_mul, map_neg, map_pow]
  rw [hcoordQ, truncatedDVREquiv_uniformizer, hcoordUinv]
  rw [htarget]

/-! Phase-specialized endpoint.  Its conclusion is exactly the `hcoord`
premise of `selectedQFieldAtRadius_quadratic_phase_evaluation`, with both the
field denominator and the integral numerator selected above. -/

set_option maxHeartbeats 3000000 in
theorem selectedQFieldAtRadius_quadratic_phase_coordinate
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [CharP (ResidueField E) 3]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w d j R S s : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hR : d - j ≤ R)
    (hs : s + 2 * (w + d) = w + R + S)
    (hj : j + w + d ≤ S)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : ResidueField E) (ha : a ≠ 0)
    (C Q : (ResidueField E)⸨X⸩)
    (hphaseord : (GL3LLC.FormalResidue.phase m a C).order = -((S : ℕ) : ℤ))
    (hQord : -((w + d : ℕ) : ℤ) ≤ Q.order)
    (hYord : -((w + R : ℕ) : ℤ) ≤
      (-(Q ^ 2 /
        ((2 : (ResidueField E)⸨X⸩) *
          GL3LLC.FormalResidue.phase m a C))).order) :
    let den : PowerSeries (ResidueField E) :=
      PowerSeries.C (2 : ResidueField E) *
        scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase m a C)
    let hden : IsUnit den :=
      two_mul_scaledLaurentPowerSeries_isUnit_of_order_eq S
        (GL3LLC.FormalResidue.phase m a C)
        (GL3LLC.FormalResidue.phase_ne_zero m hm a ha C) hphaseord
    truncatedDVREquiv E (3 * e) (by omega) h3 (R + 1)
        (by omega) (by omega) pi hpi
        (Ideal.Quotient.mk
          (IsLocalRing.maximalIdeal (ringOfIntegers E) ^ (R + 1))
          (selectedQuadraticPhaseIntegral E e he h3 w d j R S s hprec
            pi hpi Q den hden)) =
      Ideal.Quotient.mk
        (truncationIdeal (ResidueField E) (R + 1))
        (scaledLaurentPowerSeries (w + R)
          (-(Q ^ 2 /
            ((2 : (ResidueField E)⸨X⸩) *
              GL3LLC.FormalResidue.phase m a C)))) := by
  dsimp only
  exact selectedQFieldAtRadius_quadratic_coordinate_generic
    E e he h3 w d j R S s hprec hR hs hj pi hpi
      Q (GL3LLC.FormalResidue.phase m a C)
        (GL3LLC.FormalResidue.phase_ne_zero m hm a ha C)
        hphaseord hQord hYord

theorem selectedQFieldAtRadius_quadratic_phase_integral_identity
    (E : Type*) [Field E] [CharZero E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [CharP (ResidueField E) 3]
    (e : ℤ) (he : 0 < e)
    (h3 : ord E (3 : E) = ((3 * e : ℤ) : WithTop ℤ))
    (w d j R S s : ℕ) (hprec : ((R + 1 : ℕ) : ℤ) ≤ e)
    (hs : s + 2 * (w + d) = w + R + S)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : ResidueField E) (ha : a ≠ 0)
    (C Q : (ResidueField E)⸨X⸩)
    (hphaseord : (GL3LLC.FormalResidue.phase m a C).order = -((S : ℕ) : ℤ)) :
    let den : PowerSeries (ResidueField E) :=
      PowerSeries.C (2 : ResidueField E) *
        scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase m a C)
    let hden : IsUnit den :=
      two_mul_scaledLaurentPowerSeries_isUnit_of_order_eq S
        (GL3LLC.FormalResidue.phase m a C)
        (GL3LLC.FormalResidue.phase_ne_zero m hm a ha C) hphaseord
    ((selectedQuadraticPhaseIntegral E e he h3 w d j R S s hprec
        pi hpi Q den hden : ringOfIntegers E) : E) =
      (-(selectedQFieldAtRadius E w d j R pi Q ^ 2 /
          ((2 : E) * concreteStationaryXnu E e he h3 R S hprec
            pi hpi den hden))) *
        (pi : E) ^ (w + R) := by
  dsimp only
  exact selectedQuadraticPhaseIntegral_field_identity
    E e he h3 w d j R S s hprec hs pi hpi Q
      (PowerSeries.C (2 : ResidueField E) *
        scaledLaurentPowerSeries S (GL3LLC.FormalResidue.phase m a C))
      (two_mul_scaledLaurentPowerSeries_isUnit_of_order_eq S
        (GL3LLC.FormalResidue.phase m a C)
        (GL3LLC.FormalResidue.phase_ne_zero m hm a ha C) hphaseord)

end GL3LLC.StationaryQuadraticCoordinateBridge
