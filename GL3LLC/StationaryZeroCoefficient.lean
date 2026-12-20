import GL3LLC.StationaryCorrection

namespace GL3LLC.StationaryZeroCoefficient

/-- The zero base coefficient needs no Laurent model: zero is norm-dual,
and its quadratic phase is the value of any correction character at one. -/
theorem zero_coefficient_stationary_identity
    (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Module.Free F E] [Module.Finite F E]
    (psiF : AddChar F ℂˣ) (psiE : AddChar E ℂˣ)
    (kappa : Eˣ →* ℂˣ) (beta : E) :
    (∀ x : E, psiE ((0 : E) * x) = psiF ((0 : F) * Algebra.norm F x)) ∧
      psiE (-((0 : E) ^ 2 / ((2 : E) * beta))) = kappa 1 := by
  simp

end GL3LLC.StationaryZeroCoefficient
