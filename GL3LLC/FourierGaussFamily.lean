import GL3LLC.FourierRegularShift
import GL3LLC.FourierGaussLift

/-!
# The weight and Gaussian factor in the Fourier family

At even Swan conductor the rank-three sign contributes the minus sign
in Hasse–Davenport lifting. At odd conductor the sign is positive and
there is no residual Gaussian.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier

open CubicResidueData ResidualCharThree CubicQuadraticGauss LaurentConstants

noncomputable section

/-- The signed power of the residue cardinality for a rank-three parameter. -/
def weightFactor (k : Type) [Field k] [Finite k] (s : ℕ) : ℂ :=
  (-1 : ℂ)^(s+3) * (Nat.card k : ℂ)^(((s+3 : ℕ) : ℂ)/2)

theorem weightFactor_ne_zero (k : Type) [Field k] [Finite k] (s : ℕ) :
    weightFactor k s ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl ?_))
  exact_mod_cast (Nat.card_pos (α := k)).ne'

variable {k K : Type} [Field k] [Field K] [Finite K]

/-- An arbitrary complex power of the positive residue cardinality
obeys the constant-field extension law. -/
theorem card_power_lift (f : k →+* K) (z : ℂ) :
    (Nat.card K : ℂ) ^ z = ((Nat.card k : ℂ) ^ z) ^ constDegree f := by
  letI := f.toAlgebra
  rw [Module.natCard_eq_pow_finrank (K := k), Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

private theorem selected_nonzero (m d : ℕ) (a b : k) (ha : a ≠ 0)
    (hb : m < 3*d → b ≠ 0) (hp : ¬ 3 ∣ m) :
    (if 3*d < m then a else b) ≠ 0 := by
  split
  · exact ha
  · exact hb (by omega)

variable [Finite k] [CharP k 3] [CharP K 3]

theorem residualGauss_ne_zero (m d : ℕ) (a b : k) (ha : a ≠ 0)
    (hb : m < 3*d → b ≠ 0) (hp : ¬ 3 ∣ m) :
    residualGauss m d a b ≠ 0 := by
  letI := Fintype.ofFinite k
  unfold residualGauss
  split
  · intro h
    have hs := G_sq k (by rw [ringChar.eq k 3]; decide)
      _ (gaussian_psi_ne_one k) _ (selected_nonzero m d a b ha hb hp)
    have hh := finiteQuadraticChar_sq k (neg_ne_zero.mpr one_ne_zero)
    rw [← hs, h] at hh
    norm_num at hh
  · exact one_ne_zero

/-- The parity sign is exactly the Hasse–Davenport sign when a
quadratic sum is present. -/
theorem signed_residual_lift (f : k →+* K) (m d : ℕ) (a b : k)
    (ha : a ≠ 0) (hb : m < 3*d → b ≠ 0) (hp : ¬ 3 ∣ m) :
    (-1 : ℂ) ^ (max m (3*d) + 3) * residualGauss m d (f a) (f b) =
      ((-1 : ℂ) ^ (max m (3*d) + 3) * residualGauss m d a b) ^ constDegree f := by
  letI := Fintype.ofFinite k
  letI := Fintype.ofFinite K
  rcases Nat.even_or_odd (max m (3*d)) with he | ho
  · have hh := he.add_odd (by decide : Odd (3 : ℕ))
    rw [residualGauss, residualGauss, if_pos he, if_pos he, hh.neg_one_pow,
      neg_one_mul, neg_one_mul]
    have hs : (if 3*d < m then f a else f b) = f (if 3*d < m then a else b) := by
      split <;> rfl
    rw [hs]
    exact gauss_lift f _ (selected_nonzero m d a b ha hb hp)
  · have hh := ho.add_odd (by decide : Odd (3 : ℕ))
    simp only [residualGauss, if_neg (Nat.not_even_iff_odd.mpr ho),
      hh.neg_one_pow, one_mul, one_pow]

/-- The signed power of q and the residual sum together form a
geometrically constant factor on every finite fiber. -/
theorem gauss_family (f : k →+* K) (m d : ℕ) (a b : k)
    (ha : a ≠ 0) (hb : m < 3*d → b ≠ 0) (hp : ¬ 3 ∣ m) :
    weightFactor K (max m (3*d)) * residualGauss m d (f a) (f b) =
      (weightFactor k (max m (3*d)) * residualGauss m d a b) ^ constDegree f := by
  unfold weightFactor
  rw [mul_right_comm, signed_residual_lift f m d a b ha hb hp, card_power_lift f,
    ← mul_pow, mul_right_comm]

end

end GL3LLC.Fourier
