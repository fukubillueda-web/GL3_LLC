import Mathlib.Tactic

namespace GL3LLC.StrictKappaArithmetic

theorem coefficient_depth_bounds
    (m w j i : Nat)
    (hw : 0 < w)
    (h2w : 2 * w ≤ m)
    (hm3w : m < 3 * w)
    (hj : 0 < j)
    (hlw : w < m - j)
    (hjn : j ≤ 3 * w - m)
    (hi : i ≤ (3 * w - m - j) / 3) :
    1 ≤ (m - j) - w - i ∧
    1 ≤ ((m - j + 2) / 3) - i := by
  constructor
  · omega
  · have hgap : 3 * w - m - j < m - j := by
      omega
    have hceil :
        m - j ≤ ((m - j + 2) / 3) * 3 := by
      omega
    have hdiv :
        (3 * w - m - j) / 3 < (m - j + 2) / 3 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 3)]
      exact lt_of_lt_of_le hgap hceil
    omega


theorem stationary_precision_above_kappa
    (m w j : Nat)
    (hw : 0 < w)
    (h2w : 2 * w ≤ m)
    (hj : 0 < j)
    (hm3w : m < 3 * w) :
    3 * w - m < j + w := by
  omega

end GL3LLC.StrictKappaArithmetic
