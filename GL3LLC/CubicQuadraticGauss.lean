import LanglandsFirstMainLemma.FiniteField.QuadraticPhase
import GL3LLC.StationaryManuscriptGaussian

/-!
# The quadratic constants in residue characteristic three

The normalized sum is the literal positive-square-root normalization in
`lem:cubic-quadratic-constants`. Its identities specialize the existing
finite-field quadratic Gauss-sum theorems; no Gauss theory is assumed anew.
-/

open LanglandsFirstMainLemma
open scoped BigOperators

namespace GL3LLC.CubicQuadraticGauss

variable (k : Type*) [Field k] [Fintype k]

/-- The manuscript's literal normalized quadratic sum. -/
noncomputable def G (Psi : FiniteAddChar k) (z : k) : ℂ :=
  (Real.sqrt (Fintype.card k : ℝ) : ℂ)⁻¹ * ∑ x : k, Psi (z * x ^ 2)

/-- Positive square-root normalization agrees with the established total
phase for a nondegenerate quadratic sum. -/
theorem G_eq_quadraticPhase (hchar : ringChar k ≠ 2)
    (Psi : FiniteAddChar k) (hPsi : Psi ≠ 1) (z : k) (hz : z ≠ 0) :
    G k Psi z = quadraticPhase Psi (2 * z) 0 := by
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hchar
  have ha : (2 : k) * z ≠ 0 := mul_ne_zero h2 hz
  have hsum : quadraticSum Psi (2 * z) 0 = ∑ x : k, Psi (z * x ^ 2) := by
    have hcoeff : (2 * z : k) / 2 = z := by field_simp
    simp only [quadraticSum, hcoeff, zero_mul, add_zero]
  rw [quadraticPhase, phase_of_ne_zero (quadraticSum_ne_zero hchar hPsi ha 0),
    quadraticSum_norm hchar hPsi ha 0, hsum]
  simp only [G, div_eq_mul_inv, mul_comm]

/-- Scaling a nondegenerate quadratic sum multiplies it by the actual
finite quadratic character. -/
theorem G_eq_quadraticChar_mul (hchar : ringChar k ≠ 2)
    (Psi : FiniteAddChar k) (hPsi : Psi ≠ 1) (z : k) (hz : z ≠ 0) :
    G k Psi z = finiteQuadraticChar k z * G k Psi 1 := by
  unfold G
  rw [sum_quadratic_eq_gaussSum hchar hPsi hz,
    sum_quadratic_eq_gaussSum hchar hPsi one_ne_zero]
  simp only [map_one, one_mul]
  ring

/-- Every nondegenerate pure quadratic sum has the standard exact square. -/
theorem G_sq (hchar : ringChar k ≠ 2)
    (Psi : FiniteAddChar k) (hPsi : Psi ≠ 1) (z : k) (hz : z ≠ 0) :
    G k Psi z ^ 2 = finiteQuadraticChar k (-1) := by
  rw [G_eq_quadraticPhase k hchar Psi hPsi z hz]
  simpa using quadraticPhase_sq hchar hPsi
    (mul_ne_zero (Ring.two_ne_zero hchar) hz) (0 : k)

/-- The second displayed identity of the cubic quadratic-constants lemma. -/
theorem G_one_sq (hchar : ringChar k ≠ 2)
    (Psi : FiniteAddChar k) (hPsi : Psi ≠ 1) :
    G k Psi 1 ^ 2 = finiteQuadraticChar k (-1) :=
  G_sq k hchar Psi hPsi 1 one_ne_zero

/-- In characteristic three, `2=-1` turns the quadratic square and scaling
identities into the manuscript's cubic identity. -/
theorem G_div_two_cube [CharP k 3]
    (Psi : FiniteAddChar k) (hPsi : Psi ≠ 1) (z : k) (hz : z ≠ 0) :
    G k Psi (z / 2) ^ 3 = G k Psi z := by
  have hchar : ringChar k ≠ 2 := by rw [ringChar.eq k 3]; norm_num
  have htwo : (2 : k) = -1 := by
    have hthree : (3 : k) = 0 := CharP.cast_eq_zero k 3
    linear_combination hthree
  have hdiv : z / 2 = -z := by rw [htwo, div_neg, div_one]
  have hneg : finiteQuadraticChar k (-z) =
      finiteQuadraticChar k (-1) * finiteQuadraticChar k z := by
    rw [← neg_one_mul z]
    exact (finiteQuadraticChar k).map_mul' (-1) z
  calc
    G k Psi (z / 2) ^ 3 = G k Psi (-z) ^ 2 * G k Psi (-z) := by
      rw [hdiv, pow_succ]
    _ = finiteQuadraticChar k (-1) *
        (finiteQuadraticChar k (-z) * G k Psi 1) := by
      rw [G_sq k hchar Psi hPsi (-z) (neg_ne_zero.mpr hz),
        G_eq_quadraticChar_mul k hchar Psi hPsi (-z) (neg_ne_zero.mpr hz)]
    _ = finiteQuadraticChar k (-1) ^ 2 *
        (finiteQuadraticChar k z * G k Psi 1) := by rw [hneg]; ring
    _ = G k Psi z := by
      rw [finiteQuadraticChar_sq k (neg_ne_zero.mpr one_ne_zero), one_mul,
        G_eq_quadraticChar_mul k hchar Psi hPsi z hz]

section LocalField

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- The manuscript Gaussian is literally `G(D0*aStar/2)` in the even case. -/
theorem manuscriptGaussian_even_eq_G
    (Psi : FiniteAddChar (ResidueField E)) (D0 aStar : ResidueField E)
    (n : ℕ) (hn : Even n) :
    letI := residueFieldFintype E
    StationaryManuscriptGaussian.manuscriptGaussian E Psi D0 aStar n =
      G (ResidueField E) Psi (D0 * aStar / 2) := by
  simp only [StationaryManuscriptGaussian.manuscriptGaussian, if_pos hn, G, residueCard]

/-- Cubing the actual even-parity manuscript Gaussian removes its factor
of two in residue characteristic three. -/
theorem manuscriptGaussian_even_cube [CharP (ResidueField E) 3]
    (Psi : FiniteAddChar (ResidueField E)) (hPsi : Psi ≠ 1)
    (D0 aStar : ResidueField E) (hD0 : D0 ≠ 0) (ha : aStar ≠ 0)
    (n : ℕ) (hn : Even n) :
    letI := residueFieldFintype E
    StationaryManuscriptGaussian.manuscriptGaussian E Psi D0 aStar n ^ 3 =
      G (ResidueField E) Psi (D0 * aStar) := by
  letI := residueFieldFintype E
  rw [manuscriptGaussian_even_eq_G E Psi D0 aStar n hn]
  exact G_div_two_cube (ResidueField E) Psi hPsi (D0 * aStar) (mul_ne_zero hD0 ha)

end LocalField
end GL3LLC.CubicQuadraticGauss
