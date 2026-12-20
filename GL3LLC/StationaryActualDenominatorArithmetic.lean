import GL3LLC.CubicStationaryArithmetic
import Mathlib.Tactic

namespace GL3LLC.CubicStationaryArithmetic

theorem actual_c_remainder_quadratic_phase_depth
    {m w d : Nat}
    (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hm3w : m < 3 * w)
    (hprime : ¬ 3 ∣ m)
    (hj : statDepth m w d ≤ d) :
    w + 2 * d + 3 * statDepth m w d ≤ 2 * S m d + 2 := by
  have hjk := low_stationary_implies_kstar hm hw hmw hprime hj
  have hdw := (low_stationary_correction_range hm hw hmw hm3w hprime hj).1
  have hjpos := (stationary_basic (d := d) hm hw hmw hprime).2.1
  have hSwd : w + d ≤ S m d := by
    rw [hjk] at hjpos
    unfold kstar at hjpos
    omega
  have hjEq : statDepth m w d + w + d = S m d := by
    rw [hjk]
    unfold kstar
    omega
  have hSle : S m d ≤ 2 * w + d := by
    omega
  omega

end GL3LLC.CubicStationaryArithmetic
