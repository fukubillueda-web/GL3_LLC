import GL3LLC.CubicDiscriminantCharacter

/-!
# The actual cubic discriminant character on norms at arbitrary integer order

For any integer `S`, an element of order `-S` determines the integral unit `a = y * pi ^ S`.
The residue of its actual norm, together with the two parity rows of the
discriminant character, gives its value on `Norm y`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicDiscriminantNormValueInt

open GL3LLC.CubicDiscriminantCharacter GL3LLC.StationaryLeadingTrace
open GL3LLC.ClassicalQuadraticNormCharacter

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E]

/-- The value on the norm of an arbitrary element of order `-S`, with
its actual leading integral unit and residue. -/
theorem exists_discriminantCharacter_norm_value
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (S : ℤ) (y : Eˣ) (hy : ord E (y : E) = (-S : WithTop ℤ)) :
    letI := residueFieldFintype F
    ∃ a : ringOfIntegers E,
      (a : E) = (y : E) * (pi : E) ^ S ∧
      ord E (a : E) = 0 ∧ IsUnit a ∧ residueMap E a ≠ 0 ∧
      (discriminantCharacter F E hchar hres pi hpi (normUnits F E y) : ℂ) =
        if Even w then
          finiteQuadraticChar (ResidueField F)
            (-(r.symm (leadingDerivativeResidue F E w pi hpi hderiv))) ^ S
        else
          finiteQuadraticChar (ResidueField F)
            (r.symm (leadingDerivativeResidue F E w pi hpi hderiv)) ^ S *
          finiteQuadraticChar (ResidueField F) (r.symm (residueMap E a)) := by
  letI := residueFieldFintype F
  have haOrder : ord E ((y : E) * (pi : E) ^ S) = 0 := by
    have hS : S • (1 : WithTop ℤ) = (S : WithTop ℤ) := by
      cases S with
      | ofNat n => simp
      | negSucc n =>
        rw [negSucc_zsmul]
        have h : (n + 1) • (1 : WithTop ℤ) =
            (((n + 1) • (1 : ℤ) : ℤ) : WithTop ℤ) :=
          (WithTop.coe_nsmul (1 : ℤ) (n + 1)).symm
        rw [h, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
        congr
        rw [Int.negSucc_eq]
        simp
    rw [ord_mul, hy, ord_zpow, ord_uniformizer E hpi, hS]
    norm_cast
    simp
  let a : ringOfIntegers E := ⟨(y : E) * (pi : E) ^ S,
    (mem_lattice_zero_iff E).1 (by rw [mem_lattice, haOrder]; rfl)⟩
  have haValue : (a : E) = (y : E) * (pi : E) ^ S := rfl
  have haOrder' : ord E (a : E) = 0 := haOrder
  have haRes : residueMap E a ≠ 0 := by
    intro hz
    have hmem := (residueMap_eq_zero_iff E a).1 hz
    rw [mem_lattice, haOrder'] at hmem
    norm_cast at hmem
  have haUnit : IsUnit a := (IsLocalRing.residue_ne_zero_iff_isUnit a).1 haRes
  refine ⟨a, haValue, haOrder', haUnit, haRes, ?_⟩
  have hnRes := CubicNormResidue.integralNorm_residue_eq_cube
    F E hdeg hres hchar w pi hpi hderiv r hr a
  have hbaseRes : r.symm (residueMap E a) ≠ 0 := (map_ne_zero r.symm).2 haRes
  have hnUnit : IsUnit (integralNorm F E a) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
    rw [hnRes]
    exact pow_ne_zero _ hbaseRes
  let v : (ringOfIntegers F)ˣ := hnUnit.unit
  have hv : (v : ringOfIntegers F) = integralNorm F E a := hnUnit.unit_spec
  have hfactor : integralUnit F v =
      normUnits F E y * normUniformizerUnit F E pi hpi ^ S := by
    apply Units.ext
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
    change ((v : ringOfIntegers F) : F) =
      Algebra.norm F (y : E) * Algebra.norm F (pi : E) ^ S
    rw [hv, coe_integralNorm, haValue, map_mul, Algebra.norm_zpow]
  let delta := discriminantCharacter F E hchar hres pi hpi
  have hprod : (delta (normUnits F E y) : ℂ) *
      (delta (normUniformizerUnit F E pi hpi) : ℂ) ^ S =
      (delta (integralUnit F v) : ℂ) := by
    rw [hfactor, map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val]
  have hpowSq : ((delta (normUniformizerUnit F E pi hpi) : ℂ) ^ S) ^ 2 = 1 := by
    simpa only [delta, discriminantCharacter, map_zpow, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
      Units.val_one] using congrArg Units.val
        (quadraticNormCharacter_sq F (residue_char_ne_two F hchar)
          (discriminantUnit F E hres pi hpi) (normUniformizerUnit F E pi hpi ^ S))
  have hvalue : (delta (normUnits F E y) : ℂ) =
      (delta (integralUnit F v) : ℂ) *
        (delta (normUniformizerUnit F E pi hpi) : ℂ) ^ S := by
    calc
      (delta (normUnits F E y) : ℂ) =
          (delta (normUnits F E y) : ℂ) *
            ((delta (normUniformizerUnit F E pi hpi) : ℂ) ^ S) ^ 2 := by
        rw [hpowSq, mul_one]
      _ = ((delta (normUnits F E y) : ℂ) *
          (delta (normUniformizerUnit F E pi hpi) : ℂ) ^ S) *
          (delta (normUniformizerUnit F E pi hpi) : ℂ) ^ S := by ring
      _ = _ := by rw [hprod]
  change (delta (normUnits F E y) : ℂ) = _
  rw [hvalue]
  by_cases hw : Even w
  · obtain ⟨hunit, hnormpi⟩ := discriminantCharacter_even
      F E hdeg hres hchar w hw pi hpi hderiv r hr
    rw [if_pos hw, hunit, hnormpi, one_mul]
  · obtain ⟨hunit, hnormpi⟩ := discriminantCharacter_odd
      F E hdeg hres hchar w (Nat.not_even_iff_odd.mp hw) pi hpi hderiv r hr
    rw [if_neg hw, hunit, hnormpi, hv, hnRes]
    have hcube : finiteQuadraticChar (ResidueField F)
        ((r.symm (residueMap E a)) ^ 3) =
        finiteQuadraticChar (ResidueField F) (r.symm (residueMap E a)) := by
      rw [map_pow, pow_succ, finiteQuadraticChar_sq _ hbaseRes, one_mul]
    rw [hcube, mul_comm]

end GL3LLC.CubicDiscriminantNormValueInt
