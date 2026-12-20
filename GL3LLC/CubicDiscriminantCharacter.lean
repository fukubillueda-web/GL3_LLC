import GL3LLC.CubicDiscriminantSquareClass
import GL3LLC.CubicNormResidue
import GL3LLC.QuadraticNormCharacterProperties

/-!
# The actual cubic discriminant character

The parameter is the discriminant of the canonical uniformizer power
basis. Its proved square class and the classical quadratic tame-symbol
formula determine its values on integral units and the norm uniformizer.
No induction constant is supplied or computed here.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicDiscriminantCharacter

open GL3LLC.CubicDiscriminantSquareClass GL3LLC.StationaryLeadingTrace
open GL3LLC.ClassicalQuadraticNormCharacter

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E]

/-- The actual nonzero discriminant of the canonical uniformizer basis. -/
noncomputable def discriminantUnit
    (hres : residueDegree F E = 1) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) : Fˣ :=
  Units.mk0 (Algebra.discr F (uniformizerPowerBasis F E hres pi hpi).basis)
    (Algebra.discr_not_zero_of_basis F (uniformizerPowerBasis F E hres pi hpi).basis)

omit [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E] in
theorem residue_char_ne_two (hchar : residueCharacteristic F = 3) :
    ringChar (ResidueField F) ≠ 2 := by
  change residueCharacteristic F ≠ 2
  rw [hchar]
  norm_num

/-- The quadratic norm character of the actual cubic discriminant. -/
noncomputable def discriminantCharacter
    (hchar : residueCharacteristic F = 3)
    (hres : residueDegree F E = 1) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) : ContinuousQuasiChar F :=
  quadraticNormCharacter F (residue_char_ne_two F hchar)
    (discriminantUnit F E hres pi hpi)

/-- The norm of the chosen uniformizer, retained as an actual field unit. -/
noncomputable def normUniformizerUnit
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E)) : Fˣ :=
  normUnits F E (Units.mk0 (pi : E) hpi.ne_zero)

/-- The explicit tame-symbol formula for the actual discriminant character.
Its coefficient is the base residue coordinate of the actual derivative. -/
theorem discriminantCharacter_tame_formula
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (v : (ringOfIntegers F)ˣ) (s : ℤ) :
    letI := residueFieldFintype F
    (discriminantCharacter F E hchar hres pi hpi
      (integralUnit F v * normUniformizerUnit F E pi hpi ^ s) : ℂ) =
      finiteQuadraticChar (ResidueField F) (-1) ^ ((w : ℤ) * s) *
      finiteQuadraticChar (ResidueField F)
        (-(r.symm (leadingDerivativeResidue F E w pi hpi hderiv))) ^ s *
      finiteQuadraticChar (ResidueField F) (residueMap F (v : ringOfIntegers F)) ^ w := by
  letI := residueFieldFintype F
  let d0 := r.symm (leadingDerivativeResidue F E w pi hpi hderiv)
  have hd0 : d0 ≠ 0 := by
    dsimp only [d0]
    exact (map_ne_zero r.symm).2 (leadingDerivativeResidue_ne_zero F E w pi hpi hderiv)
  have ht : IsUnit (-(teichmuller F d0) : ringOfIntegers F) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).1
    change residueMap F (-(teichmuller F d0)) ≠ 0
    simpa only [map_neg, residueMap_teichmuller] using neg_ne_zero.mpr hd0
  let u : (ringOfIntegers F)ˣ := ht.unit
  have hu : (u : ringOfIntegers F) = -(teichmuller F d0) := ht.unit_spec
  let a : Fˣ := integralUnit F u * normUniformizerUnit F E pi hpi ^ (w : ℤ)
  have haValue : (a : F) = -(teichmuller F d0 : F) * Algebra.norm F (pi : E) ^ w := by
    simp only [a, Units.val_mul, zpow_natCast]
    change ((u : ringOfIntegers F) : F) * Algebra.norm F (pi : E) ^ w = _
    rw [hu]
    rfl
  obtain ⟨c, hc, hdisc⟩ := exists_discriminant_square_factor F E hdeg hres hchar
    w pi hpi hderiv r hr
  have hparam : (discriminantUnit F E hres pi hpi : F) = (a : F) * c ^ 2 := by
    rw [haValue]
    exact hdisc
  have hcharEq := QuadraticNormCharacterProperties.quadraticNormCharacter_eq_of_mul_sq
    F (residue_char_ne_two F hchar) a (discriminantUnit F E hres pi hpi) c hc hparam
  change (quadraticNormCharacter F (residue_char_ne_two F hchar)
    (discriminantUnit F E hres pi hpi) _ : ℂ) = _
  rw [hcharEq]
  have hnormPi : (ValuativeRel.valuation F).IsUniformizer
      (normUniformizerUnit F E pi hpi : F) :=
    CubicNormResidue.norm_uniformizer F E hres (pi : E) hpi
  have hformula := quadraticNormCharacter_tame F (residue_char_ne_two F hchar)
    a (normUniformizerUnit F E pi hpi) hnormPi u v (w : ℤ) s rfl
  simpa only [hu, map_neg, residueMap_teichmuller, zpow_natCast] using hformula

/-- Values of the actual discriminant character on units and the norm
uniformizer, before the parity of `w` is selected. -/
theorem discriminantCharacter_unit_and_uniformizer
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z) :
    letI := residueFieldFintype F
    (∀ v : (ringOfIntegers F)ˣ,
      (discriminantCharacter F E hchar hres pi hpi (integralUnit F v) : ℂ) =
        finiteQuadraticChar (ResidueField F) (residueMap F (v : ringOfIntegers F)) ^ w) ∧
    (discriminantCharacter F E hchar hres pi hpi (normUniformizerUnit F E pi hpi) : ℂ) =
      finiteQuadraticChar (ResidueField F) (-1) ^ w *
        finiteQuadraticChar (ResidueField F)
          (-(r.symm (leadingDerivativeResidue F E w pi hpi hderiv))) := by
  letI := residueFieldFintype F
  constructor
  · intro v
    simpa only [zpow_zero, mul_one, mul_zero, one_mul] using
      discriminantCharacter_tame_formula F E hdeg hres hchar w pi hpi hderiv r hr v 0
  · have h := discriminantCharacter_tame_formula F E hdeg hres hchar
      w pi hpi hderiv r hr 1 1
    simpa only [integralUnit, map_one, Units.val_one, zpow_one, one_mul,
      mul_one, one_pow, zpow_natCast] using h

/-- Even different shift: the discriminant character is trivial on
integral units and has the unramified value prescribed in the manuscript. -/
theorem discriminantCharacter_even
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (hw : Even w) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z) :
    letI := residueFieldFintype F
    (∀ v : (ringOfIntegers F)ˣ,
      (discriminantCharacter F E hchar hres pi hpi (integralUnit F v) : ℂ) = 1) ∧
    (discriminantCharacter F E hchar hres pi hpi (normUniformizerUnit F E pi hpi) : ℂ) =
      finiteQuadraticChar (ResidueField F)
        (-(r.symm (leadingDerivativeResidue F E w pi hpi hderiv))) := by
  letI := residueFieldFintype F
  obtain ⟨hunit, hpiValue⟩ := discriminantCharacter_unit_and_uniformizer
    F E hdeg hres hchar w pi hpi hderiv r hr
  obtain ⟨n, hn⟩ := hw
  have hwpow : w = 2 * n := by omega
  constructor
  · intro v
    rw [hunit, hwpow, pow_mul, finiteQuadraticChar_sq _
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).2 v.isUnit), one_pow]
  · have hsign : finiteQuadraticChar (ResidueField F) (-1) ^ w = 1 := by
      rw [hwpow, pow_mul,
        finiteQuadraticChar_sq _ (neg_ne_zero.mpr one_ne_zero), one_pow]
    rw [hpiValue, hsign, one_mul]

/-- Odd different shift: the unit restriction is the residue quadratic
character and the norm-uniformizer value is the quadratic character of `D0`. -/
theorem discriminantCharacter_odd
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (hw : Odd w) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z) :
    letI := residueFieldFintype F
    (∀ v : (ringOfIntegers F)ˣ,
      (discriminantCharacter F E hchar hres pi hpi (integralUnit F v) : ℂ) =
        finiteQuadraticChar (ResidueField F) (residueMap F (v : ringOfIntegers F))) ∧
    (discriminantCharacter F E hchar hres pi hpi (normUniformizerUnit F E pi hpi) : ℂ) =
      finiteQuadraticChar (ResidueField F)
        (r.symm (leadingDerivativeResidue F E w pi hpi hderiv)) := by
  letI := residueFieldFintype F
  obtain ⟨hunit, hpiValue⟩ := discriminantCharacter_unit_and_uniformizer
    F E hdeg hres hchar w pi hpi hderiv r hr
  obtain ⟨n, hn⟩ := hw
  have hwpow : w = 2 * n + 1 := by omega
  constructor
  · intro v
    rw [hunit, hwpow, pow_succ, pow_mul, finiteQuadraticChar_sq _
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).2 v.isUnit), one_pow, one_mul]
  · have hsign : finiteQuadraticChar (ResidueField F) (-1) ^ w =
        finiteQuadraticChar (ResidueField F) (-1) := by
      rw [hwpow, pow_succ, pow_mul,
        finiteQuadraticChar_sq _ (neg_ne_zero.mpr one_ne_zero), one_pow, one_mul]
    rw [hpiValue, hsign]
    have hneg : finiteQuadraticChar (ResidueField F)
        (-(r.symm (leadingDerivativeResidue F E w pi hpi hderiv))) =
        finiteQuadraticChar (ResidueField F) (-1) *
          finiteQuadraticChar (ResidueField F)
            (r.symm (leadingDerivativeResidue F E w pi hpi hderiv)) := by
      rw [← neg_one_mul]
      exact (finiteQuadraticChar (ResidueField F)).map_mul' _ _
    rw [hneg, ← mul_assoc, ← pow_two,
      finiteQuadraticChar_sq _ (neg_ne_zero.mpr one_ne_zero), one_mul]

end GL3LLC.CubicDiscriminantCharacter
