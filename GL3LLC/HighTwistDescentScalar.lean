import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Defs

/-!
# Scalar descent of the high-twist identity

The two squared induction formulas cancel the lambda factor and force
the comparison ratio to have order dividing twice the extension degree.
The remaining possible order is a power of three, so the prime-to-three
degree suffices to descend the identity.
-/

namespace GL3LLC.HighTwistDescentScalar

variable {n : ℕ} {L δ R A B C D : ℂ}

/-- Squaring the two induction identities removes the signs. No division
by the induction constant or the restricted factors is required. -/
theorem ratio_pow (hδ : δ ≠ 0) (hB : B ≠ 0) (hR : R = A * δ / B ^ 3)
    (hA : (L ^ 3 * C) ^ 2 = (A ^ n) ^ 2)
    (hline : (L * D) ^ 2 = (B ^ n) ^ 2)
    (hC : C = (δ ^ n)⁻¹ * D ^ 3) :
    R ^ (2 * n) = 1 := by
  have hmul : C * δ ^ n = D ^ 3 := by
    rw [hC, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero n hδ), one_mul]
  have hpow : (A ^ n * δ ^ n) ^ 2 = ((B ^ n) ^ 3) ^ 2 := by
    calc
      _ = (L ^ 3 * (C * δ ^ n)) ^ 2 := by rw [mul_pow, ← hA, ← mul_pow, mul_assoc]
      _ = ((L * D) ^ 3) ^ 2 := by rw [hmul, mul_pow L]
      _ = _ := by rw [pow_right_comm (L * D), hline, pow_right_comm (B ^ n)]
  rw [hR, Nat.mul_comm, pow_mul, div_pow, mul_pow, pow_right_comm B, div_pow,
    hpow, div_self (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hB)))]

/-- The prime-to-three and three-primary order constraints force
the exact base-field identity. -/
theorem descend (hn : ¬ 3 ∣ n) (hδ : δ ≠ 0) (hB : B ≠ 0)
    (hR : R = A * δ / B ^ 3) (htors : ∃ k : ℕ, R ^ (3 ^ k) = 1)
    (hA : (L ^ 3 * C) ^ 2 = (A ^ n) ^ 2)
    (hline : (L * D) ^ 2 = (B ^ n) ^ 2)
    (hC : C = (δ ^ n)⁻¹ * D ^ 3) :
    A = δ⁻¹ * B ^ 3 := by
  obtain ⟨k, hk⟩ := htors
  have hcop : (3 ^ k).Coprime (2 * n) :=
    ((by decide : Nat.Coprime 3 2).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr hn)).pow_left k
  have he : R = 1 := (pow_eq_one_iff_of_coprime hcop).mp
    ⟨hk, ratio_pow hδ hB hR hA hline hC⟩
  rw [hR, div_eq_iff (pow_ne_zero _ hB), one_mul] at he
  rw [← he, mul_comm A, inv_mul_cancel_left₀ hδ]

end GL3LLC.HighTwistDescentScalar
