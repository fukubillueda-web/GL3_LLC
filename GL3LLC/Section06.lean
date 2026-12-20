import GL3LLC.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Translate

/-!
# Section 6: finite stationary sums and conductor arithmetic

This file checks the elementary algebra behind the two ranges of Theorem 6.3.
In particular, it verifies the factorization of the even high-twist
three-variable stationary sum as the cube of the rank-one sum.
-/

namespace GL3LLC

open scoped BigOperators

universe u v

/-- In the low-twist range (3d<m), the maximum conductor is (m). -/
theorem low_twist_max_conductor {m d : Nat} (h : 3 * d < m) :
    max m (3 * d) = m :=
  Nat.max_eq_left (Nat.le_of_lt h)

/-- In the high-twist range (m<3d), the maximum conductor is (3d). -/
theorem high_twist_max_conductor {m d : Nat} (h : m < 3 * d) :
    max m (3 * d) = 3 * d :=
  Nat.max_eq_right (Nat.le_of_lt h)

/-- If the twisting Swan conductor is (d=2a), then the high-twist conductor
is (3d=6a), and its half-depth is (3a), exactly as used in the even case
of Theorem 6.3. -/
theorem even_high_twist_depth (a : Nat) :
    3 * (2 * a) = 2 * (3 * a) ∧ (3 * (2 * a)) / 2 = 3 * a := by
  have hmul : 3 * (2 * a) = 2 * (3 * a) := by
    calc
      3 * (2 * a) = (3 * 2) * a := (Nat.mul_assoc 3 2 a).symm
      _ = (2 * 3) * a := by rw [Nat.mul_comm 3 2]
      _ = 2 * (3 * a) := Nat.mul_assoc 2 3 a
  constructor
  · exact hmul
  · rw [hmul]
    exact Nat.mul_div_right (3 * a) (by decide)

/-- The elementary tensor-product identity behind the diagonal representatives:
a fully separated three-variable sum is the cube of its one-variable sum. -/
theorem triple_product_sum_cube
    {ι : Type u} {R : Type v} [Fintype ι] [CommSemiring R]
    (f : ι → R) :
    (∑ x₁, ∑ x₂, ∑ x₃, f x₁ * f x₂ * f x₃) =
      (∑ x, f x) ^ 3 := by
  rw [pow_three]
  rw [Fintype.sum_mul_sum]
  rw [Fintype.sum_mul_sum]
  simp_rw [Finset.mul_sum, mul_assoc]

/-- Including a common normalization factor preserves the cube factorization.
This is the exact formal shape of the normalized high-twist even stationary
sum in Theorem 6.3. -/
theorem normalized_triple_product_sum_cube
    {ι : Type u} {R : Type v} [Fintype ι] [CommSemiring R]
    (r : R) (f : ι → R) :
    r ^ 3 * (∑ x₁, ∑ x₂, ∑ x₃, f x₁ * f x₂ * f x₃) =
      (r * ∑ x, f x) ^ 3 := by
  rw [triple_product_sum_cube, mul_pow]

/-- The map ((x,y)\mapsto x-y) has exactly (|G|) preimages over each
value.  This is the counting step used when the even low-twist plane is
collapsed to a one-variable Gaussian. -/
theorem sum_difference_fibers
    {G : Type u} {M : Type v}
    [AddCommGroup G] [Fintype G] [AddCommMonoid M]
    (f : G → M) :
    (∑ y, ∑ x, f (x - y)) =
      Fintype.card G • (∑ z, f z) := by
  calc
    (∑ y, ∑ x, f (x - y)) = ∑ y : G, ∑ x, f x := by
      apply Finset.sum_congr rfl
      intro y hy
      exact sum_translate y f
    _ = Fintype.card G • (∑ z, f z) := by simp

end GL3LLC
