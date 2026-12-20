import GL3LLC.BoundaryConstruction
import GL3LLC.StrictResidueCharacter

/-!
# Residue identities for the initial boundary character

The quartic gives the correction on the top unit layer and the equality
of the two cube phases. Both calculations include the case of a zero
initial linear coefficient.
-/

namespace GL3LLC.BoundaryQuarticResidues

open BoundaryConstruction CubicResidueData ResidualCharThree

variable {k : Type*} [Field k] {C D y : k} (hD : D ≠ 0)
  (hy : y ^ 4 - C * y ^ 3 + D ^ 2 = 0)

include hD hy

theorem root_ne_zero : y ≠ 0 :=
  boundaryQuartic_root_ne_zero (C := C) hD (by simpa [boundaryQuartic] using hy)

theorem root_ne_C : y ≠ C := by
  intro h
  subst C
  apply pow_ne_zero 2 hD
  linear_combination hy

theorem ratio : C / y = 1 + (y ^ 2 / D)⁻¹ ^ 2 := by
  have hy0 := root_ne_zero hD hy
  field_simp
  linear_combination -hy

/-- The Artin–Schreier difference also holds when the initial parameter
is a pure cube root. -/
theorem difference [CharP k 3] :
    C ^ 2 / D - y ^ 2 / D = (y ^ 2 / D)⁻¹ ^ 3 - (y ^ 2 / D)⁻¹ := by
  by_cases hC : C ≠ 0
  · exact boundaryQuartic_root_difference_char_three hC hD (by simpa [boundaryQuartic] using hy)
  have hC0 : C = 0 := not_ne_iff.mp hC
  subst C
  have hy0 := root_ne_zero hD hy
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_sub]
  field_simp
  linear_combination -(y^4 + D^2) * hy + (y^4 * D^2) * h3

/-- The standard absolute-trace character identifies the two negative
residue classes in the cube compatibility condition. -/
theorem phase [Fintype k] [CharP k 3] :
    absoluteTraceAddCharThreeUnits k standardPsi0 (-(C ^ 2 / D)) =
      absoluteTraceAddCharThreeUnits k standardPsi0 (-(y ^ 2 / D)) := by
  let x := (y ^ 2 / D)⁻¹
  have he : -(C ^ 2 / D) + x ^ 3 = -(y ^ 2 / D) + x := by
    dsimp [x]
    linear_combination -difference hD hy
  have hv := congrArg (absoluteTraceAddCharThreeUnits k standardPsi0) he
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    absoluteTraceAddCharThreeUnits_cube] at hv
  exact mul_right_cancel hv

variable {a b d : k} (ha : a ≠ 0) (hb : b ≠ 0)
  (hab : a ^ 3 = D * b ^ 2) (hd : d = y * b / a ^ 2)

include ha hb hab hd

omit hD hy in
/-- The leading-character condition after substituting the derivative
residue is equivalent to the original quartic. -/
theorem action_iff :
    d ^ 3 * (C * b / a ^ 2 - d) = (a⁻¹) ^ 2 ↔ y ^ 4 - C * y ^ 3 + D ^ 2 = 0 := by
  have h6 : a ^ 6 = D ^ 2 * b ^ 4 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, hab]
    ring
  rw [hd]
  field_simp
  rw [h6]
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 4 hb)
    linear_combination -h
  · intro h
    linear_combination -(b ^ 4) * h

/-- On the test element the correction contributes exactly the missing
coefficient `C - y`. -/
theorem action : a / (a * d ^ 3 * b) = C - y := by
  have hy0 := root_ne_zero hD hy
  have hd0 : d ≠ 0 := by
    rw [hd]
    exact div_ne_zero (mul_ne_zero hy0 hb) (pow_ne_zero 2 ha)
  have he := (action_iff ha hb hab hd).mpr hy
  have hc : C * b / a ^ 2 - d = (C - y) * b / a ^ 2 := by rw [hd, sub_mul, sub_div]
  rw [hc, ← mul_div_assoc, inv_pow, ← one_div,
    div_left_inj' (pow_ne_zero 2 ha)] at he
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hd0)) hb)]
  linear_combination -a * he

end GL3LLC.BoundaryQuarticResidues
