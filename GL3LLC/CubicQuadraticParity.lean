import GL3LLC.CubicQuadraticGauss

/-!
# The four parity cases of the cubic quadratic constants

This is a calculation with the literal normalized finite quadratic sum
and the finite quadratic character. It asserts no local induction formula.
-/

namespace GL3LLC.CubicQuadraticParity

open LanglandsFirstMainLemma CubicQuadraticGauss

private theorem pow_eq_parity_of_sq_eq_one (z : ℂ) (hz : z ^ 2 = 1) (n : ℕ) :
    z ^ n = if Even n then 1 else z := by
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨r, hr⟩ := even_iff_exists_two_mul.mp hn
    rw [if_pos hn, hr, pow_mul, hz, one_pow]
  · obtain ⟨r, hr⟩ := hn.exists_bit1
    rw [if_neg (Nat.not_even_iff_odd.mpr hn), hr, pow_succ, pow_mul, hz, one_pow, one_mul]

/-- The literal four-parity identity in residue characteristic three.
The three displayed factors are the finite constants that occur in the
induction, discriminant-character, and residual-Gaussian comparison. -/
theorem quadratic_constants_parity
    (k : Type*) [Field k] [Fintype k] [CharP k 3]
    (Psi : FiniteAddChar k) (hPsi : Psi ≠ 1)
    (D a : k) (hD : D ≠ 0) (ha : a ≠ 0)
    (w S : ℕ) (hSw : w ≤ S) :
    (if Even w then finiteQuadraticChar k (-D) else G k Psi 1) *
      (if Even w then finiteQuadraticChar k (-D) ^ S
        else finiteQuadraticChar k D ^ S * finiteQuadraticChar k a)⁻¹ *
      (if Even (S - w) then G k Psi (D * a / 2) else 1) =
      if Even S then G k Psi a else 1 := by
  have hchar : ringChar k ≠ 2 := by rw [ringChar.eq k 3]; norm_num
  have htwo : (2 : k) = -1 := by
    have hthree : (3 : k) = 0 := CharP.cast_eq_zero k 3
    linear_combination hthree
  have he : finiteQuadraticChar k (-1) ^ 2 = 1 :=
    finiteQuadraticChar_sq k (neg_ne_zero.mpr one_ne_zero)
  have hd : finiteQuadraticChar k D ^ 2 = 1 := finiteQuadraticChar_sq k hD
  have hqa : finiteQuadraticChar k a ^ 2 = 1 := finiteQuadraticChar_sq k ha
  have hnegD : finiteQuadraticChar k (-D) =
      finiteQuadraticChar k (-1) * finiteQuadraticChar k D := by
    rw [← neg_one_mul D, map_mul]
  have hcoeff : finiteQuadraticChar k (D * a / 2) =
      finiteQuadraticChar k (-1) * finiteQuadraticChar k D *
        finiteQuadraticChar k a := by
    rw [htwo, div_neg, div_one, ← neg_one_mul (D * a), map_mul, map_mul]
    ring
  have hGauss : G k Psi (D * a / 2) =
      finiteQuadraticChar k (-1) * finiteQuadraticChar k D *
        finiteQuadraticChar k a * G k Psi 1 := by
    rw [G_eq_quadraticChar_mul k hchar Psi hPsi _
      (div_ne_zero (mul_ne_zero hD ha) (Ring.two_ne_zero hchar)), hcoeff]
  have hA := G_eq_quadraticChar_mul k hchar Psi hPsi a ha
  have hG := G_one_sq k hchar Psi hPsi
  have hpowD := pow_eq_parity_of_sq_eq_one (finiteQuadraticChar k D) hd S
  have hpowNeg := pow_eq_parity_of_sq_eq_one (finiteQuadraticChar k (-D))
    (finiteQuadraticChar_sq k (neg_ne_zero.mpr hD)) S
  have hinv (z : ℂ) (hz : z ^ 2 = 1) : z⁻¹ = z :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hz)
  rw [hpowD, hpowNeg, hGauss, hA, hnegD]
  by_cases hw : Even w <;> by_cases hS : Even S
  · simp only [hw, hS, Nat.even_sub hSw, iff_self, if_true,
      inv_one, mul_one]
    calc
      _ = finiteQuadraticChar k (-1) ^ 2 * finiteQuadraticChar k D ^ 2 *
          (finiteQuadraticChar k a * G k Psi 1) := by ring
      _ = _ := by rw [he, hd]; ring
  · simp only [hw, hS, Nat.even_sub hSw, iff_true, if_true, if_false,
      mul_one, mul_inv_rev, hinv _ he, hinv _ hd]
    calc
      _ = finiteQuadraticChar k (-1) ^ 2 * finiteQuadraticChar k D ^ 2 := by ring
      _ = _ := by rw [he, hd]; ring
  · simp only [hw, hS, Nat.even_sub hSw, iff_false, if_true, if_false,
      not_true_eq_false, one_mul, mul_one, hinv _ hqa]
    ring
  · simp only [hw, hS, Nat.even_sub hSw, iff_self, if_true, if_false,
      mul_inv_rev, hinv _ hd, hinv _ hqa]
    calc
      _ = finiteQuadraticChar k (-1) * finiteQuadraticChar k D ^ 2 *
          finiteQuadraticChar k a ^ 2 * G k Psi 1 ^ 2 := by ring
      _ = finiteQuadraticChar k (-1) ^ 2 := by rw [hd, hqa, hG]; ring
      _ = 1 := he

end GL3LLC.CubicQuadraticParity
