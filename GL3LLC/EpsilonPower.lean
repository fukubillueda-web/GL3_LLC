import GL3LLC.CubicScalarTwist
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Dependence of an epsilon factor on the complex variable

For equation (epsilon-exponent) the integer exponent is the Swan conductor.
The values at 1/2 and -1/2 recover the central constant and then the exponent.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.EpsilonPower

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The power of the residue cardinality in the epsilon factor. -/
noncomputable def power (n : ℤ) (s : ℂ) : ℂ :=
  (residueCard F : ℂ) ^ ((n : ℂ) * (1 / 2 - s))

theorem power_half (n : ℤ) : power F n (1 / 2) = 1 := by
  simp [power]

private theorem one_lt_residueCard_real : 1 < (residueCard F : ℝ) := by
  letI := residueFieldFintype F
  have h : 1 < residueCard F := Fintype.one_lt_card (α := ResidueField F)
  exact_mod_cast h

theorem power_ne_zero (n : ℤ) (s : ℂ) : power F n s ≠ 0 := by
  apply Complex.cpow_ne_zero_iff.mpr
  left
  exact_mod_cast (zero_lt_one.trans (one_lt_residueCard_real F)).ne'

theorem power_triple (n : ℤ) (s : ℂ) : power F (3 * n) s = (power F n s) ^ 3 := by
  unfold power
  rw [← Complex.cpow_nat_mul, Int.cast_mul, mul_assoc]
  norm_num

theorem power_eq_of_residueDegree_one (E : Type) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    [ValuativeExtension F E] (hres : residueDegree F E = 1) (n : ℤ) (s : ℂ) :
    power E n s = power F n s := by
  unfold power
  rw [residueCard_eq_of_residueDegree_eq_one F E hres]

theorem exponent_recovery {a b : ℂ} {m n : ℤ} (ha : a ≠ 0)
    (h : ∀ s : ℂ, a * power F m s = b * power F n s) : m = n := by
  have hab : a = b := by simpa only [power_half, mul_one] using h (1 / 2)
  subst b
  have heq := mul_left_cancel₀ ha (h (-(1 / 2)))
  rw [power, power, show (1 / 2 : ℂ) - -(1 / 2) = 1 by ring, mul_one, mul_one,
    Complex.cpow_intCast, Complex.cpow_intCast] at heq
  apply (zpow_right_strictMono₀ (one_lt_residueCard_real F)).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_natCast] using heq

end GL3LLC.EpsilonPower
