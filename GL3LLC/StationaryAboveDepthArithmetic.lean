import GL3LLC.CubicStationaryArithmetic
import Mathlib.Tactic

namespace GL3LLC.CubicStationaryArithmetic

theorem above_stationary_formal_order_positive
    {m w d : Nat}
    (hdj : d < statDepth m w d) :
    0 < (S m d : Int) - (w : Int) - 2 * (d : Int) := by
  have hle : statDepth m w d ≤ kstar m w d := by
    unfold statDepth
    exact Nat.min_le_left _ _
  have hdk : d < kstar m w d := lt_of_lt_of_le hdj hle
  unfold kstar at hdk
  have hwd : w + d ≤ S m d := by omega
  rw [Nat.sub_sub] at hdk
  have hdk' : d < S m d - (w + d) := hdk
  have hsum : w + d + d < S m d := by omega
  have hsumInt :
      (w : Int) + (d : Int) + (d : Int) < (S m d : Int) := by
    exact_mod_cast hsum
  omega

end GL3LLC.CubicStationaryArithmetic
