import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The exponent of an integral on determinant shells

On a positive interval of convergence a lower bound on the exponents of
the integrand bounds the exponent of any nonzero monomial represented
by the integral. The proof compares with a fixed interior point and uses
the extra power of the dilation parameter to force decay at zero.
-/

open MeasureTheory Filter Topology

namespace GL3LLC.GeneralIwahori

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (f : X → ℂ) (e : X → ℤ) (m : ℤ) (c : ℂ) (hc : c ≠ 0)
  (he : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, 0 < z → z < δ →
    Integrable (fun x => f x * (z : ℂ) ^ e x) μ ∧
      (∫ x, f x * (z : ℂ) ^ e x ∂μ) = c * (z : ℂ) ^ (-m))

include hc he

/-- A nonzero monomial cannot start below the support of the integral. -/
theorem shell_lower (r : ℤ) (hr : ∀ x, f x ≠ 0 → r ≤ e x) : r ≤ -m := by
  obtain ⟨δ, hδ, h⟩ := he
  obtain ⟨z, hz, hzδ⟩ := exists_between hδ
  have hz' : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  let B := ∫ x, ‖f x * (z : ℂ) ^ e x‖ ∂μ
  by_contra! hl
  have hlim : Tendsto (fun t : ℝ => B * t) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hh.const_mul B
  have hpos : 0 < ‖c * (z : ℂ) ^ (-m)‖ := norm_pos_iff.mpr (mul_ne_zero hc (zpow_ne_zero _ hz'))
  apply hpos.not_ge
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have htδ : z * t < δ := (mul_lt_of_lt_one_right hz ht1).trans hzδ
  -- Renormalize at z * t so the integral is fixed while each term decays at least as t.
  have heq : (∫ x, f x * ((z * t : ℝ) : ℂ) ^ e x * (t : ℂ) ^ m ∂μ) =
      c * (z : ℂ) ^ (-m) := by
    rw [integral_mul_const, (h (z * t) (mul_pos hz ht0) htδ).2,
      Complex.ofReal_mul, mul_zpow, ← mul_assoc c, mul_assoc (c * (z : ℂ) ^ (-m)),
      ← zpow_add₀ ht', neg_add_cancel, zpow_zero, mul_one]
  rw [← heq]
  unfold B
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((h z hz hzδ).1.norm.mul_const t)
  apply Filter.Eventually.of_forall
  intro x
  by_cases hfx : f x = 0
  · simp [hfx]
  rw [Complex.ofReal_mul, mul_zpow, ← mul_assoc (f x), mul_assoc (f x * (z : ℂ) ^ e x),
      ← zpow_add₀ ht', norm_mul, norm_zpow, Complex.norm_of_nonneg ht0.le]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he' : 1 ≤ e x + m := by
    have := hr x hfx
    omega
  simpa only [zpow_one] using (zpow_right_strictAnti₀ ht0 ht1).antitone he'

/-- For a single shell, two evaluations recover its exponent exactly. -/
theorem shell_exact (r : ℤ) (hr : ∀ x, f x ≠ 0 → e x = r) : r = -m := by
  obtain ⟨δ, hδ, h⟩ := he
  obtain ⟨z, hz, hzδ⟩ := exists_between hδ
  obtain ⟨t, ht0, ht1⟩ := exists_between (show (0 : ℝ) < 1 by norm_num)
  have hz' : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have htδ : z * t < δ := (mul_lt_of_lt_one_right hz ht1).trans hzδ
  have hfun : (fun x => f x * ((z * t : ℝ) : ℂ) ^ e x) =
      fun x => f x * (z : ℂ) ^ e x * (t : ℂ) ^ r := by
    funext x
    by_cases hfx : f x = 0
    · simp [hfx]
    rw [Complex.ofReal_mul, mul_zpow, hr x hfx, mul_assoc]
  have hval := (h (z * t) (mul_pos hz ht0) htδ).2
  rw [hfun, integral_mul_const, (h z hz hzδ).2, Complex.ofReal_mul, mul_zpow,
    ← mul_assoc c] at hval
  have hh := mul_left_cancel₀ (mul_ne_zero hc (zpow_ne_zero (-m) hz')) hval
  rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, Complex.ofReal_inj] at hh
  exact zpow_right_injective₀ ht0 ht1.ne hh

end GL3LLC.GeneralIwahori
