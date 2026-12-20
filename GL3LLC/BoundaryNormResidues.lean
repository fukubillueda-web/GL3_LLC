import GL3LLC.BoundaryDerivativeResidue
import GL3LLC.DepressedBounds
import GL3LLC.BoundaryQuarticResidues

/-!
# Norm and derivative residues in the boundary case

Taking norms of the normalized parameter identifies the norm digit D
with the cube of the leading coefficient, up to the square of the
uniformizer ratio b. These identities hold also for the pure cubic.
For the parameter with lifted linear coefficient they identify the
derivative residue and the residue of s²/N, and evaluate the quartic
action in `lem:boundary-field-correction`.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicTwistResidue StationaryLeadingTrace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)

/-- The norm of the parameter field's uniformizer. -/
noncomputable abbrev normPi : ringOfIntegers F := integralNorm F A.E A.pi

theorem normPi_val : (A.normPi : F) = Algebra.norm F (A.pi : A.E) :=
  coe_integralNorm F A.E A.pi

theorem normPi_uniformizer :
    (ValuativeRel.valuation F).IsUniformizer (A.normPi : F) := by
  rw [A.normPi_val]
  exact CubicNormResidue.norm_uniformizer F A.E A.res _ A.uniformizer

/-- The normalized parameter has exact norm [a]³/ρᵐ. -/
theorem normalized_norm (a : ResidueField F) (hn : A.Normalized a) :
    A.N * (A.normPi : F) ^ m = (teichmuller F a : F) ^ 3 := by
  have ht := congrArg (Algebra.norm F) (show A.β * (A.pi : A.E)^m = _ from hn)
  rwa [map_mul, map_pow, Algebra.norm_algebraMap, A.degree, ← A.normPi_val] at ht

theorem depressed_norm_eq (hp : ¬ 3 ∣ m) (N s : F)
    (he : A.β ^ 3 + algebraMap F A.E s * A.β = algebraMap F A.E N) : A.N = N := by
  simpa only [map_zero, add_zero, mul_zero, zero_pow (by decide : 3 ≠ 0)]
    using A.depressed_norm hp N s he 0

theorem depressed_norm_order (hp : ¬ 3 ∣ m) (N s : F)
    (he : A.β ^ 3 + algebraMap F A.E s * A.β = algebraMap F A.E N) :
    ord F N = ((-(m : ℤ)) : WithTop ℤ) := by
  rw [← A.depressed_norm_eq hp N s he]
  exact A.norm_order

theorem normalized_depressed_norm (hp : ¬ 3 ∣ m) (a : ResidueField F)
    (hn : A.Normalized a) (N s : F)
    (he : A.β ^ 3 + algebraMap F A.E s * A.β = algebraMap F A.E N) :
    N * (A.normPi : F) ^ m = (teichmuller F a : F) ^ 3 := by
  rw [← A.depressed_norm_eq hp N s he]
  exact A.normalized_norm a hn

section Ratio

variable (h : ℕ) (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))

/-- The integral ratio of the two uniformizers. -/
noncomputable def normPiRatio : ringOfIntegers F :=
  ⟨(A.normPi : F) / (ϖ : F), (ord_nonneg_iff_mem_integer F _).mp (by
    rw [ord_div, ord_uniformizer F A.normPi_uniformizer, ord_uniformizer F hϖ]
    simp)⟩

theorem normPiRatio_val :
    (A.normPiRatio ϖ hϖ : F) = (A.normPi : F) / (ϖ : F) := rfl

/-- The ratio digit b at level h. -/
noncomputable def normPiDigit : ResidueField F := residueMap F (A.normPiRatio ϖ hϖ ^ h)

theorem normPiDigit_ne_zero : A.normPiDigit h ϖ hϖ ≠ 0 := by
  rw [normPiDigit, map_pow]
  apply pow_ne_zero
  rw [Ne, residueMap_eq_zero_iff, mem_lattice, normPiRatio_val, ord_div,
    ord_uniformizer F A.normPi_uniformizer, ord_uniformizer F hϖ]
  norm_cast

/-- A norm of order −m has a nonzero digit D at level m. -/
theorem norm_digit_ne_zero (N : F) (hN : ord F N = ((-(m : ℤ)) : WithTop ℤ)) :
    residueMap F (leadingUnit F ϖ hϖ m N hN) ≠ 0 := by
  rw [Ne, residueMap_eq_zero_iff, mem_lattice]
  change ¬ ((1 : ℤ) : WithTop ℤ) ≤ ord F (N * (ϖ : F) ^ m)
  rw [ord_mul, hN, ord_pow, ord_uniformizer F hϖ]
  norm_cast
  simp

end Ratio

/-- Comparing the norm uniformizer with ϖ accounts for the factor b².
No condition on the linear coefficient is required. -/
theorem norm_residue (h : ℕ) (hm : m = 2 * h) (hp : ¬ 3 ∣ m)
    (a : ResidueField F) (hn : A.Normalized a) (N s : F)
    (he : A.β ^ 3 + algebraMap F A.E s * A.β = algebraMap F A.E N)
    (hN : ord F N = ((-(m : ℤ)) : WithTop ℤ))
    (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F)) :
    a ^ 3 = residueMap F (leadingUnit F ϖ hϖ m N hN) * A.normPiDigit h ϖ hϖ ^ 2 := by
  have ht : teichmuller F a ^ 3 =
      leadingUnit F ϖ hϖ m N hN * (A.normPiRatio ϖ hϖ ^ h) ^ 2 := by
    apply Subtype.ext
    simp only [Subring.coe_pow, Subring.coe_mul, normPiRatio_val]
    change (teichmuller F a : F) ^ 3 =
      N * (ϖ : F) ^ m * (((A.normPi : F) / (ϖ : F)) ^ h) ^ 2
    rw [← A.normalized_depressed_norm hp a hn N s he, ← pow_mul,
      Nat.mul_comm h 2, ← hm, div_pow]
    field_simp [hϖ.ne_zero]
  simpa only [normPiDigit, map_mul, map_pow, residueMap_teichmuller] using
    congrArg (residueMap F) ht

/-- In the norm uniformizer, the leading digit of the lifted second
coefficient is yb. -/
theorem liftSecond_residue (h : ℕ) (ϖ : ringOfIntegers F)
    (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F)) (s : F)
    (hs : ord F s = ((-(h : ℤ)) : WithTop ℤ))
    (y : ResidueField F) (hy : s = liftSecond h ϖ y) :
    residueMap F (leadingUnit F A.normPi A.normPi_uniformizer h s hs) =
      y * A.normPiDigit h ϖ hϖ := by
  have ht : leadingUnit F A.normPi A.normPi_uniformizer h s hs =
      teichmuller F y * A.normPiRatio ϖ hϖ ^ h := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_pow, normPiRatio_val]
    change s * (A.normPi : F) ^ h = _
    rw [hy, liftSecond, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
    ring
  rw [ht, map_mul, residueMap_teichmuller]
  rfl

/-- If v lifts the scaled second coefficient C, then s²/N is integral
with residue C²/D. This includes the initial coefficient s = 0. -/
theorem exists_boundary_ratio (h : ℕ) (hm : m = 2 * h) (N s : F)
    (hN : ord F N = ((-(m : ℤ)) : WithTop ℤ))
    (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))
    (v : ringOfIntegers F) (hv : (v : F) = s * (ϖ : F) ^ h) :
    ∃ t : ringOfIntegers F, (t : F) = s ^ 2 / N ∧
      residueMap F t = residueMap F v ^ 2 / residueMap F (leadingUnit F ϖ hϖ m N hN) := by
  let u := leadingUnit F ϖ hϖ m N hN
  have hu : ord F (u : F) = ((0 : ℤ) : WithTop ℤ) := by
    change ord F (N * (ϖ : F) ^ m) = _
    rw [ord_mul, hN, ord_pow, ord_uniformizer F hϖ]
    norm_cast
    simp
  have hmem : (v : F) ^ 2 / (u : F) ∈ lattice F 0 := by
    apply (div_mem_lattice_iff F _ _ 0 0 hu).mpr
    rw [zero_add, mem_lattice_zero_iff]
    exact pow_mem v.property 2
  let t : ringOfIntegers F := ⟨_, (mem_lattice_zero_iff F).mp hmem⟩
  have htu : t * u = v ^ 2 := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_pow]
    exact div_mul_cancel₀ _ ((ord_ne_top_iff F).mp (by rw [hu]; simp))
  refine ⟨t, ?_, ?_⟩
  · change (v : F) ^ 2 / (N * (ϖ : F) ^ m) = _
    rw [hv, mul_pow, ← pow_mul, Nat.mul_comm h 2, ← hm]
    exact mul_div_mul_right _ _ (pow_ne_zero _ hϖ.ne_zero)
  · rw [eq_div_iff (norm_digit_ne_zero ϖ hϖ N hN), ← map_mul, htu, map_pow]

/-- The ratio used in the cube phase for a linear coefficient lifted
from y. -/
theorem exists_liftSecond_ratio (h : ℕ) (hm : m = 2 * h) (N s : F)
    (hN : ord F N = ((-(m : ℤ)) : WithTop ℤ))
    (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))
    (y : ResidueField F) (hy : s = liftSecond h ϖ y) :
    ∃ t : ringOfIntegers F, (t : F) = s ^ 2 / N ∧
      residueMap F t = y ^ 2 / residueMap F (leadingUnit F ϖ hϖ m N hN) := by
  have hv : (teichmuller F y : F) = s * (ϖ : F) ^ h := by
    rw [hy, liftSecond, zpow_neg, zpow_natCast, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hϖ.ne_zero), mul_one]
  simpa only [residueMap_teichmuller] using
    exists_boundary_ratio h hm N s hN ϖ hϖ (teichmuller F y) hv

variable (h : ℕ) (hm : m = 2 * h) (hp : ¬ 3 ∣ m)
  (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)
  (N s : F) (he : A.β ^ 3 + algebraMap F A.E s * A.β = algebraMap F A.E N)
  (hN : ord F N = ((-(m : ℤ)) : WithTop ℤ))
  (ϖ : ringOfIntegers F) (hϖ : (ValuativeRel.valuation F).IsUniformizer (ϖ : F))
  (y : ResidueField F)

include hm hp ha hn he in
/-- The residue ratio written using the leading digit in the norm
uniformizer. -/
theorem boundary_ratio_eq :
    y ^ 2 / residueMap F (leadingUnit F ϖ hϖ m N hN) =
      a * (y * A.normPiDigit h ϖ hϖ / a ^ 2) ^ 2 := by
  have hab := A.norm_residue h hm hp a hn N s he hN ϖ hϖ
  rw [div_pow, mul_pow, ← mul_div_assoc, div_eq_div_iff
    (norm_digit_ne_zero ϖ hϖ N hN) (pow_ne_zero _ (pow_ne_zero _ ha))]
  linear_combination a * y ^ 2 * hab

variable [CharZero F] (hchar : residueCharacteristic F = 3) (hh : 0 < h)
  (hdiff : A.HasDifferent h) (hs : ord F s = ((-(h : ℤ)) : WithTop ℤ))
  (hy : s = liftSecond h ϖ y)

/-- The derivative residue in the base residue field. -/
noncomputable abbrev derivativeDigit : ResidueField F :=
  A.resEquiv.symm (leadingDerivativeResidue F A.E h A.pi A.uniformizer hdiff)

omit [CharZero F] in
theorem derivativeDigit_ne_zero : A.derivativeDigit h hdiff ≠ 0 :=
  (map_ne_zero_iff _ A.resEquiv.symm.injective).mpr
    (leadingDerivativeResidue_ne_zero F A.E h A.pi A.uniformizer hdiff)

include hm hp ha hn he hchar hh hs hy

theorem boundary_derivative_digit :
    A.derivativeDigit h hdiff = y * A.normPiDigit h ϖ hϖ / a ^ 2 := by
  rw [derivativeDigit, A.boundary_derivative_residue hchar h hh hm hp hdiff a ha hn
    N s he hs A.normPi A.normPi_uniformizer A.normPi_val, RingEquiv.symm_apply_apply,
    A.liftSecond_residue h ϖ hϖ s hs y hy]

include hN

/-- For the lifted coefficient the two expressions for r₁ agree. -/
theorem boundary_ratio_derivative :
    ∃ t : ringOfIntegers F, (t : F) = s ^ 2 / N ∧
      residueMap F t = y ^ 2 / residueMap F (leadingUnit F ϖ hϖ m N hN) ∧
      residueMap F t = a * A.derivativeDigit h hdiff ^ 2 := by
  obtain ⟨t, ht, hr⟩ := exists_liftSecond_ratio h hm N s hN ϖ hϖ y hy
  refine ⟨t, ht, hr, ?_⟩
  rw [hr, A.boundary_derivative_digit h hm hp a ha hn N s he ϖ hϖ y hchar hh hdiff hs hy]
  exact A.boundary_ratio_eq h hm hp a ha hn N s he hN ϖ hϖ y

/-- On a quartic root, the correction coefficient computed from the
field derivative supplies the difference between the two linear digits. -/
theorem boundary_quartic_action (C : ResidueField F)
    (hroot : y ^ 4 - C * y ^ 3 + residueMap F (leadingUnit F ϖ hϖ m N hN) ^ 2 = 0) :
    a / (a * A.derivativeDigit h hdiff ^ 3 * A.normPiDigit h ϖ hϖ) = C - y :=
  BoundaryQuarticResidues.action (norm_digit_ne_zero ϖ hϖ N hN) hroot ha
    (A.normPiDigit_ne_zero h ϖ hϖ) (A.norm_residue h hm hp a hn N s he hN ϖ hϖ)
    (A.boundary_derivative_digit h hm hp a ha hn N s he ϖ hϖ y hchar hh hdiff hs hy)

end GL3LLC.CubicParameter
