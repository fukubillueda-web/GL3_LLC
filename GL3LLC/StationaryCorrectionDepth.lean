import GL3LLC.StationaryCanonicalFormalData

open LanglandsFirstMainLemma
open scoped LaurentSeries PowerSeries

namespace GL3LLC.StationaryCorrectionDepth

open GL3LLC.CorrectionCharacter

/-- Exact pole and nonvanishing for the correction coefficient constructed
from arbitrary nonzero normalized jets; no leading-coefficient certificate
or normalization to one is needed for this fact. -/
theorem actual_correction_nonzero_and_order
    {k : Type*} [Field k] [CharP k 3]
    (m w : ℕ) (hprime : ¬ 3 ∣ m) (hm3w : m < 3 * w)
    (a : k) (ha : a ≠ 0)
    (W D : k⸨X⸩) (hW : W ≠ 0) (hD : D ≠ 0)
    (hWord : W.order = 0) (hDord : D.order = (w : ℤ)) :
    actualNegativeCorrectionCoefficient (m : ℤ) a W D ≠ 0 ∧
      (actualNegativeCorrectionCoefficient (m : ℤ) a W D).order =
        -((3 * w - m : ℕ) : ℤ) := by
  have hm : ¬ (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hprime
  have hWlead : W.leadingCoeff ≠ 0 := by
    exact (HahnSeries.leadingCoeff_eq_zero.not).2 hW
  have hDlead : D.leadingCoeff ≠ 0 := by
    exact (HahnSeries.leadingCoeff_eq_zero.not).2 hD
  have hord := actualNegativeCorrectionCoefficient_order
    (m : ℤ) (w : ℤ) hm a W.leadingCoeff D.leadingCoeff
    ha hWlead hDlead W D hW hD hWord hDord rfl rfl (by omega)
  have hord' : (actualNegativeCorrectionCoefficient (m : ℤ) a W D).order =
      -((3 * w - m : ℕ) : ℤ) := by
    rw [hord]
    omega
  refine ⟨?_, hord'⟩
  intro hzero
  rw [hzero, HahnSeries.order_zero] at hord
  omega

/-- The full correction-character precision is valid in the extension
valuation ring, including the boundary `m=2*w`. -/
theorem correction_precision
    (m w : ℕ) (e : ℤ) (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m) (hwE : (w : ℤ) ≤ 3 * e) :
    0 < 3 * w - m ∧ ((3 * w - m + 1 : ℕ) : ℤ) ≤ 3 * e := by
  have hm3 : m % 3 ≠ 0 := by
    intro hz
    exact hprime (Nat.dvd_iff_mod_eq_zero.mpr hz)
  constructor
  · omega
  · omega

end GL3LLC.StationaryCorrectionDepth
