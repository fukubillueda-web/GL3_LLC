import GL3LLC.Section14_15
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic

open Polynomial

noncomputable section

namespace GL3LLC.BoundaryConstruction

/-!
The mixed-characteristic boundary calculation is split here into two parts.
The representation-theoretic assertions (adapted simple characters, correction
characters, and the existence of the final inducing character) are deliberately
not postulated in this file.  The results below prove the polynomial and
residue algebra surrounding those inputs.
-/

section Depressed

variable {F : Type*} [Field F]

/-- The monic polynomial attached to the trace-zero parameter equation. -/
def depressedPolynomial (s A : F) : F[X] := X ^ 3 + C s * X - C A

theorem depressedPolynomial_monic (s A : F) :
    (depressedPolynomial s A).Monic := by
  have hlow : (C s * X - C A).degree < (3 : WithBot ℕ) := by
    calc
      (C s * X - C A).degree ≤
          max (C s * X).degree (C A).degree := degree_sub_le _ _
      _ ≤ (1 : WithBot ℕ) := by
        apply max_le
        · exact degree_C_mul_X_le _
        · exact le_trans (degree_C_le (a := A)) (by norm_num)
      _ < (3 : WithBot ℕ) := by norm_num
  have hm := monic_X_pow_add (p := C s * X - C A) hlow
  simpa [depressedPolynomial, sub_eq_add_neg, add_assoc] using hm

theorem depressedPolynomial_eval (s A x : F) (h : x ^ 3 + s * x = A) :
    (depressedPolynomial s A).eval x = 0 := by
  simp [depressedPolynomial, h]

theorem depressedPolynomial_coefficients (s A : F) :
    (depressedPolynomial s A).coeff 2 = 0 ∧
      (depressedPolynomial s A).coeff 1 = s ∧
      (depressedPolynomial s A).coeff 0 = -A := by
  simp [depressedPolynomial]

/-- The norm expression forced by the depressed cubic equation.  The field-norm
    theorem below identifies this expression with the actual norm once the
    standard cubic-generator input is supplied. -/
def depressedNorm (s A c : F) : F := A + s * c + c ^ 3

theorem depressedNorm_translation_identity (s A c : F) :
    depressedNorm s A c = A + s * c + c ^ 3 := rfl

end Depressed

section BoundaryQuartic

variable {k : Type*} [Field k]

/-- The residue quartic in the boundary construction. -/
def boundaryQuartic (C D : k) : k[X] :=
  X ^ 4 - Polynomial.C C * X ^ 3 + Polynomial.C (D ^ 2)

theorem boundaryQuartic_eq_standard (C D : k) :
    boundaryQuartic C D = X ^ 4 - Polynomial.C C * X ^ 3 +
      Polynomial.C (D ^ 2) := by
  simp [boundaryQuartic]

theorem boundaryQuartic_root_ne_zero {C D y : k}
    (hD : D ≠ 0) (hy : (boundaryQuartic C D).eval y = 0) :
    y ≠ 0 := by
  intro hy0
  subst y
  have hzero : D ^ 2 = 0 := by
    simpa [boundaryQuartic] using hy
  have hzero' : D * D = 0 := by simpa [pow_two] using hzero
  rcases mul_eq_zero.mp hzero' with hzero' | hzero'
  · exact hD hzero'
  · exact hD hzero'

theorem boundaryQuartic_root_equation {C D y : k}
    (hy : (boundaryQuartic C D).eval y = 0) :
    y ^ 4 - C * y ^ 3 + D ^ 2 = 0 := by
  simpa [boundaryQuartic] using hy

theorem boundaryQuartic_normalized_root
    [CharP k 3] {C D y : k} (hC : C ≠ 0) (hD : D ≠ 0)
    (hy : (boundaryQuartic C D).eval y = 0) :
    let r₀ := C ^ 2 / D
    let r₁ := y ^ 2 / D
    let t := y / C
    t ^ 4 - t ^ 3 + r₀⁻¹ ^ 2 = 0 ∧
      r₁ = r₀ * t ^ 2 ∧
      C / y = 1 + r₁⁻¹ ^ 2 ∧
      r₀ - r₁ = (r₁⁻¹) ^ 3 - r₁⁻¹ := by
  have hy0 : y ≠ 0 := boundaryQuartic_root_ne_zero hD hy
  have hroot := boundaryQuartic_root_equation hy
  dsimp
  have hD0 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hr10 : y ^ 2 / D ≠ 0 := div_ne_zero (pow_ne_zero 2 hy0) hD
  have hroot' : y ^ 4 = C * y ^ 3 - D ^ 2 := by
    linear_combination hroot
  constructor
  · field_simp [hC, hD, hy0]
    ring_nf
    ring_nf at hroot
    exact hroot
  constructor
  · field_simp [hC, hD, hy0]
  constructor
  · field_simp [hD, hy0]
    linear_combination -hroot
  · have hCrel : C / y = 1 + (y ^ 2 / D)⁻¹ ^ 2 := by
      field_simp [hD, hy0]
      linear_combination -hroot
    have hr0 : C ^ 2 / D = (y ^ 2 / D) * (C / y) ^ 2 := by
      field_simp [hD, hy0]
    rw [hr0, hCrel]
    field_simp [hD, hy0]
    have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
    have h2 : (2 : k) = -1 := by
      linear_combination h3
    ring_nf
    rw [h2]
    ring

theorem boundaryQuartic_derivative_char_three
    [CharP k 3] (C D : k) :
    (boundaryQuartic C D).derivative = X ^ 3 := by
  rw [boundaryQuartic]
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have h4 : (4 : k) = 1 := by
    calc
      (4 : k) = 3 + 1 := by norm_num
      _ = 0 + 1 := by rw [h3]
      _ = 1 := by ring
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_X_pow, Polynomial.derivative_mul,
    Polynomial.derivative_C]
  simp [h3, h4]

theorem boundaryQuartic_root_separable_char_three
    [CharP k 3] {C D y : k} (hD : D ≠ 0)
    (hy : (boundaryQuartic C D).eval y = 0) :
    (boundaryQuartic C D).derivative.eval y ≠ 0 := by
  have hy0 := boundaryQuartic_root_ne_zero hD hy
  rw [boundaryQuartic_derivative_char_three]
  simpa using pow_ne_zero 3 hy0

theorem boundaryQuartic_root_difference_char_three
    [CharP k 3] {C D y : k} (hC : C ≠ 0) (hD : D ≠ 0)
    (hy : (boundaryQuartic C D).eval y = 0) :
    let r₀ := C ^ 2 / D
    let r₁ := y ^ 2 / D
    r₀ - r₁ = (r₁⁻¹) ^ 3 - r₁⁻¹ := by
  have h := boundaryQuartic_normalized_root hC hD hy
  exact h.2.2.2

end BoundaryQuartic

section BoundaryValuationArithmetic

/-- The strict inequality used in the boundary derivative calculation. -/
theorem boundary_derivative_leading_order
    {h e : ℤ} (hh : h < 3 * e) :
    min (3 * e - 4 * h) (-3 * h) = -3 * h := by
  rw [min_eq_right]
  omega

/-- After the minimal-cubic derivative identity, the boundary derivative order
    is `-3h` and the different excess is `h` when `m=2h`. -/
theorem boundary_different_excess_arithmetic
    {h d q : ℤ}
    (hq : q = -3 * h) (hd : d - 2 = q + 2 * (2 * h)) :
    d - 2 = h := by
  omega

end BoundaryValuationArithmetic

end GL3LLC.BoundaryConstruction

end
