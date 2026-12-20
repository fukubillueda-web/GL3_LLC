import Mathlib.Tactic

namespace GL3LLC.CubicStationaryAlgebra

/-- The exact quadratic-log identity in the proof of the cubic stationary
sum. After setting A=Tr(x), B=s₂(x), C=N(x), this is the discrepancy between
the quadratic logarithm of N(1+x) and the trace of the quadratic logarithm
of 1+x. -/
theorem quadratic_log_norm_identity
    {K : Type*} [Field K] (A B C : K) (h2 : (2 : K) ≠ 0) :
    (A + B + C) - (A + B + C) ^ 2 / 2 -
        (A - (A ^ 2 - 2 * B) / 2) =
      C - A * (B + C) - (B + C) ^ 2 / 2 := by
  field_simp [h2]
  ring

/-- Equivalent form with the square-trace T supplied separately. -/
theorem quadratic_log_norm_identity_with_trace_square
    {K : Type*} [Field K]
    (A B C T : K) (h2 : (2 : K) ≠ 0)
    (hT : T = A ^ 2 - 2 * B) :
    (A + B + C) - (A + B + C) ^ 2 / 2 -
        (A - T / 2) =
      C - A * (B + C) - (B + C) ^ 2 / 2 := by
  rw [hT]
  exact quadratic_log_norm_identity A B C h2

end GL3LLC.CubicStationaryAlgebra
