import GL3LLC.FourierDeformation
import GL3LLC.FourierGaussLift
import GL3LLC.FourierEvaluation

/-!
# Kummer characters over the deformation line

The tame symbol on a Laurent field reads off the orders and leading
coefficients of the two inputs. A Laurent unit over the polynomial
ring has constant leading coefficient, so on every finite fiber the
quadratic character is the norm pullback of the one at the origin.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier

namespace GL3LLC.Fourier

open WittPolar ClassicalQuadraticNormCharacter CloseFields LaurentConstants HahnSeries
noncomputable section
variable {k L : Type} [Field k] [Finite k] [CharP k 3] [Field L] [Finite L] [CharP L 3]

omit [CharP k 3] in
private theorem laurent_quadratic_char (x : k) :
    letI := Fintype.ofFinite k
    letI := residueFieldFintype k⸨X⸩
    finiteQuadraticChar (ResidueField k⸨X⸩) (laurentResidue k x) =
      finiteQuadraticChar k x := by
  classical
  letI := Fintype.ofFinite k
  letI := residueFieldFintype k⸨X⸩
  have he : IsSquare (laurentResidue k x) ↔ IsSquare x := by
    refine ⟨fun h => ?_, fun h => h.map (laurentResidue k)⟩
    simpa using h.map (laurentResidue k).symm
  change ((quadraticCharFun (ResidueField k⸨X⸩) (laurentResidue k x) : ℤ) : ℂ) =
    ((quadraticCharFun k x : ℤ) : ℂ)
  simp only [quadraticCharFun, he, map_eq_zero_iff _ (laurentResidue k).injective]

omit [CharP k 3] in
/-- Tame characters agree if they agree on constants and the parameter. -/
theorem laurent_tame_ext {χ ξ : ContinuousQuasiChar k⸨X⸩}
    (hχ : QuasiCharTrivialOnUnitFiltration k⸨X⸩ χ 1)
    (hξ : QuasiCharTrivialOnUnitFiltration k⸨X⸩ ξ 1)
    (hp : χ (parameterUnit k) = ξ (parameterUnit k))
    (hc : ∀ b : kˣ, χ (constantUnit k b) = ξ (constantUnit k b)) : χ = ξ := by
  apply ContinuousMonoidHom.ext
  intro x
  let u : unitGroup k⸨X⸩ := ⟨Evaluation.unitPart x,
    (mem_unitGroup_iff_ord_eq_zero _ _).mpr (Evaluation.unitPart_ord x)⟩
  let z := residueUnits k⸨X⸩ u
  let v := teichmullerLocalUnits k⸨X⸩ z
  have h : u.val / v.val ∈ unitFiltration k⸨X⸩ 1 := by
    have h' : u / v ∈ (residueUnits k⸨X⸩).ker := by
      rw [MonoidHom.mem_ker, map_div, residueUnits_teichmullerLocalUnits]
      exact div_eq_one.mpr rfl
    rw [residueUnits_ker] at h'
    exact (mem_unitFiltrationInside k⸨X⸩ (show 0 ≤ 1 by decide) _).mp h'
  let b : kˣ := Units.map (laurentResidue k).symm.toRingHom.toMonoidHom z
  have hv : v.val = constantUnit k b := by
    apply Units.ext
    rw [constantUnit_coe]
    change (teichmuller k⸨X⸩ (z : ResidueField k⸨X⸩) : k⸨X⸩) = single 0 ((laurentResidue k).symm z)
    rw [← (laurentResidue k).apply_symm_apply (z : ResidueField k⸨X⸩),
      laurent_teichmuller, laurentIntegers_coe, ofPowerSeries_C, RingEquiv.symm_apply_apply]
    rfl
  have h₁ := hχ _ h
  have h₂ := hξ _ h
  rw [map_div, div_eq_one, hv, hc] at h₁
  rw [map_div, div_eq_one, hv] at h₂
  rw [Evaluation.decompose x, map_mul, map_mul, map_zpow, map_zpow, hp]
  exact congrArg (_ * ·) (h₁.trans h₂.symm)

omit [CharP k 3] in
/-- The tame symbol in Laurent coordinates. -/
theorem quadratic_laurent (hc : ringChar (ResidueField k⸨X⸩) ≠ 2)
    (a : k⸨X⸩ˣ) (b : kˣ) (s : ℤ) :
    letI := Fintype.ofFinite k
    let r := (a : k⸨X⸩).order
    (quadraticNormCharacter k⸨X⸩ hc a (constantUnit k b * parameterUnit k ^ s) : ℂ) =
      finiteQuadraticChar k (-1) ^ (r*s) *
      finiteQuadraticChar k (a : k⸨X⸩).leadingCoeff ^ s *
      finiteQuadraticChar k (b : k) ^ r := by
  letI := Fintype.ofFinite k
  letI := residueFieldFintype k⸨X⸩
  let r := (a : k⸨X⸩).order
  let u := unitGroupMulEquivRingOfIntegers k⸨X⸩ ⟨Evaluation.unitPart a,
    (mem_unitGroup_iff_ord_eq_zero _ _).mpr (Evaluation.unitPart_ord a)⟩
  let v := teichmullerUnits k⸨X⸩ (Units.map (laurentResidue k).toRingHom.toMonoidHom b)
  have hr : unitOrder k⸨X⸩ a = r :=
    WithTop.coe_eq_coe.mp ((ord_coe_eq_unitOrder _ a).symm.trans (ord_laurent a.ne_zero))
  have hu : a = integralUnit k⸨X⸩ u * parameterUnit k ^ r := by
    rw [← hr, mul_comm]
    exact Evaluation.decompose a
  have hv : integralUnit k⸨X⸩ v = constantUnit k b := by
    apply Units.ext
    rw [constantUnit_coe]
    change (teichmuller k⸨X⸩ (laurentResidue k (b : k)) : k⸨X⸩) = _
    rw [laurent_teichmuller, laurentIntegers_coe, ofPowerSeries_C]
    rfl
  have hu' : residueMap k⸨X⸩ (u : ringOfIntegers k⸨X⸩) =
      laurentResidue k (a : k⸨X⸩).leadingCoeff := by
    rw [← laurent_residue_coeff]
    change laurentResidue k ((Evaluation.unitPart a : k⸨X⸩).coeff 0) = _
    rw [Evaluation.unitPart, hr, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
      parameterUnit_val, div_eq_mul_inv, ← zpow_neg, ← RatFunc.single_zpow,
      coeff_mul_single, zero_sub, neg_neg, mul_one, leadingCoeff_eq]
  have hv' : residueMap k⸨X⸩ (v : ringOfIntegers k⸨X⸩) =
      laurentResidue k (b : k) := residueMap_teichmuller _ _
  have ht := quadraticNormCharacter_tame _ hc a (parameterUnit k)
    ((ord_eq_one_iff_isUniformizer _ _).mp (parameterUnit_ord k)) u v r s hu
  rw [hv, hu', hv', ← map_one (laurentResidue k), ← map_neg, laurent_quadratic_char,
    laurent_quadratic_char, laurent_quadratic_char] at ht
  exact ht

private theorem quadratic_laurent_tame (hc : ringChar (ResidueField k⸨X⸩) ≠ 2)
    (a : k⸨X⸩ˣ) :
    QuasiCharTrivialOnUnitFiltration k⸨X⸩ (quadraticNormCharacter _ hc a) 1 := by
  apply square_tame _ (ringChar.eq _ 3)
  apply ContinuousMonoidHom.ext
  intro u
  rw [ContinuousMonoidHom.pow_apply]
  exact quadraticNormCharacter_sq _ _ _ _

/-- Constant extension preserves the quadratic norm character whenever the
new radicand has the same order and the corresponding leading coefficient. -/
theorem quadratic_baseChange (f : k →+* L) (h₁ : ringChar (ResidueField k⸨X⸩) ≠ 2)
    (h₂ : ringChar (ResidueField L⸨X⸩) ≠ 2) (a : k⸨X⸩ˣ) (b : L⸨X⸩ˣ)
    (ho : (b : L⸨X⸩).order = (a : k⸨X⸩).order)
    (hl : (b : L⸨X⸩).leadingCoeff = f (a : k⸨X⸩).leadingCoeff) :
    quadraticNormCharacter _ h₂ b = baseChange f (quadraticNormCharacter _ h₁ a) := by
  letI := Fintype.ofFinite k
  letI := Fintype.ofFinite L
  letI := f.toAlgebra
  apply laurent_tame_ext (quadratic_laurent_tame h₂ b)
    (baseChange_tame f _ (quadratic_laurent_tame h₁ a))
  · have hf (x : k) : finiteQuadraticChar L (f x) =
        finiteQuadraticChar k x ^ constDegree f := by
      change finiteQuadraticChar L (algebraMap k L x) =
        finiteQuadraticChar k x ^ Module.finrank k L
      rw [← norm_quadratic k L, normMulChar_apply, residueNorm, Algebra.norm_algebraMap, map_pow]
    have hminus : finiteQuadraticChar L (-1) =
        finiteQuadraticChar k (-1) ^ constDegree f := by simpa using hf (-1)
    have h₃ := quadratic_laurent h₁ a 1 1
    have h₄ := quadratic_laurent h₂ b 1 1
    simp only [map_one, zpow_one, one_mul, mul_one, Units.val_one, one_zpow] at h₃ h₄
    apply Units.ext
    rw [baseChange_parameter, Units.val_pow_eq_pow_val, h₃, h₄, hl, ho, hminus, hf,
      mul_pow]
    simp only [← zpow_natCast, ← zpow_mul]
    rw [mul_comm (constDegree f : ℤ)]
  · intro c
    have h₃ := quadratic_laurent h₁ a (normUnits k L c) 0
    have h₄ := quadratic_laurent h₂ b c 0
    simp only [mul_zero, zpow_zero, mul_one, one_mul] at h₃ h₄
    apply Units.ext
    rw [baseChange_constant, h₃, h₄, ho, ← norm_quadratic k L, normMulChar_apply,
      residueNorm, coe_normUnits, norm_apply]

/-- A Laurent unit over the affine line specializes to a single quadratic
norm character pulled back from the origin. -/
theorem relative_quadratic (G : k[X]⸨X⸩ˣ) (y : k[X] →+* L)
    (h₁ : ringChar (ResidueField k⸨X⸩) ≠ 2)
    (h₂ : ringChar (ResidueField L⸨X⸩) ≠ 2) :
    quadraticNormCharacter _ h₂ (specializeUnit y G) =
      baseChange (y.comp Polynomial.C)
        (quadraticNormCharacter _ h₁ (specializeUnit (Deformation.origin k) G)) := by
  apply quadratic_baseChange
  · rw [specializeUnit_order, specializeUnit_order]
  · obtain ⟨b,hb⟩ := leading_constant G
    rw [leadingCoeff_eq] at hb
    simp only [leadingCoeff_eq, specializeUnit_order]
    simp only [specializeUnit_val, WittLift.map_coeff,
      hb, Deformation.origin, Polynomial.coe_evalRingHom, Polynomial.eval_C, RingHom.comp_apply]

namespace Deformation

/-- The Kummer factor in the recovered character varies only through
constant-field extension, including at the origin. -/
theorem relative_kummer (D : Deformation k) (L : Type) [Field L] [Finite L] [CharP L 3]
    (y : k[X] →+* L) :
    kummer D.m D.hp (D.beta y)
      (deformedBeta_ne_zero D.a D.m D.e D.l D.ha D.hm D.hpos D.hp y) =
    baseChange (y.comp Polynomial.C)
      (kummer D.m D.hp (D.beta (origin k))
        (deformedBeta_ne_zero D.a D.m D.e D.l D.ha D.hm D.hpos D.hp (origin k))) := by
  have hu : IsUnit (-(D.m : k[X]⸨X⸩) * D.B) := by
    apply IsUnit.mul _ (deformedBeta_isUnit D.a D.m D.e D.l D.ha D.hm D.hpos D.hp)
    have h := isUnit_iff_ne_zero.mpr ((CharP.cast_eq_zero_iff k 3 D.m).not.mpr D.hp)
    simpa only [map_natCast] using
      ((h.map Polynomial.C).map (HahnSeries.C : k[X] →+* k[X]⸨X⸩)).neg
  have he {K : Type} [Field K] [CharP K 3] (z : k[X] →+* K) :
      radicand D.m D.hp (D.beta z)
        (deformedBeta_ne_zero D.a D.m D.e D.l D.ha D.hm D.hpos D.hp z) =
        specializeUnit z hu.unit := by
    apply Units.ext
    rw [specializeUnit_val, hu.unit_spec, map_mul, map_neg, map_natCast]
    rfl
  rw [kummer, kummer, he, he]
  apply relative_quadratic

end Deformation
end
end GL3LLC.Fourier
