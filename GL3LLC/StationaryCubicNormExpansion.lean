import GL3LLC.Section17DeterminantDepth
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Trace.Defs

/-!
# Actual cubic norm and quadratic trace expansions

The norm identity is obtained from the multiplication matrix on a basis
indexed by `Fin 3`.  It requires neither separability nor an infinite base
field.  The only characteristic restriction is that two be nonzero.
-/

namespace GL3LLC.StationaryCubicNormExpansion

open GL3LLC.Section17DeterminantDepth

/-- The degree-two matrix coefficient expressed without division. -/
theorem two_mul_secondCoefficient
    {R : Type*} [CommRing R] (X : Matrix (Fin 3) (Fin 3) R) :
    2 * secondCoefficient X = Matrix.trace X ^ 2 - Matrix.trace (X ^ 2) := by
  simp [secondCoefficient, Matrix.trace_fin_three, pow_two, Matrix.mul_apply,
    Fin.sum_univ_succ]
  ring

/-- Newton's degree-two identity for the actual three-by-three matrix. -/
theorem secondCoefficient_eq_trace_formula
    {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) F) :
    secondCoefficient X = (Matrix.trace X ^ 2 - Matrix.trace (X ^ 2)) / 2 := by
  apply (eq_div_iff h2).2
  simpa only [mul_comm] using two_mul_secondCoefficient X

/-- The exact norm expansion in an actual cubic field extension. -/
theorem norm_one_add_cubic
    (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hdeg : Module.finrank F E = 3) (h2 : (2 : F) ≠ 0) (x : E) :
    Algebra.norm F (1 + x) =
      1 + Algebra.trace F E x +
        ((Algebra.trace F E x) ^ 2 - Algebra.trace F E (x ^ 2)) / 2 +
        Algebra.norm F x := by
  classical
  let b : Module.Basis (Fin 3) F E := Module.finBasisOfFinrankEq F E hdeg
  simp only [Algebra.norm_eq_matrix_det b, Algebra.trace_eq_matrix_trace b,
    map_add, map_one, map_pow, det_one_add, secondCoefficient_eq_trace_formula h2]

/-- The trace of the quadratic logarithm polynomial.  Linearity proves
this even in characteristic two, where both displayed divisions are zero. -/
theorem trace_quadratic
    (F E : Type*) [Field F] [Field E] [Algebra F E] (x : E) :
    Algebra.trace F E (x - x ^ 2 / 2) =
      Algebra.trace F E x - Algebra.trace F E (x ^ 2) / 2 := by
  have hdiv : x ^ 2 / (2 : E) = (2 : F)⁻¹ • x ^ 2 := by
    rw [Algebra.smul_def, map_inv₀, map_ofNat]
    ring
  rw [hdiv, map_sub, map_smul]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

end GL3LLC.StationaryCubicNormExpansion
