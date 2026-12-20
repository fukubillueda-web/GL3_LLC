import GL3LLC.LaurentEmbeddingTaylor
import GL3LLC.WittPolar

/-!
# Laurent substitution and formal differentiation

The chain rule follows from the integer power rule on monomials
and the coefficient bounds for differentiation and substitution.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.LaurentEmbedding

noncomputable section

variable {k : Type*} [Field k]

theorem derivative_X :
    LaurentSeries.derivative k (single 1 1 : k⸨X⸩) = 1 := by
  have h := euler_single 1 (1:k)
  rw [Int.cast_one, one_mul] at h
  exact (mul_left_cancel₀ (single_ne_zero one_ne_zero)) (h.trans (mul_one _).symm)

theorem derivative_zpow (x : k⸨X⸩) (j : ℤ) :
    LaurentSeries.derivative k (x ^ j) =
      (j : k⸨X⸩) * x ^ (j-1) * LaurentSeries.derivative k x := by
  have h := (WittPolar.derivation k).leibniz_zpow x j
  rw [zsmul_eq_mul, smul_eq_mul, ← mul_assoc] at h
  exact h

theorem derivative_X_pow (n : ℕ) :
    LaurentSeries.derivative k ((single 1 1 : k⸨X⸩) ^ n) =
      (n : k⸨X⸩) * single 1 1 ^ (n-1) := by
  have h := (WittPolar.derivation k).leibniz_pow (single 1 1) n
  rw [nsmul_eq_mul, smul_eq_mul] at h
  change LaurentSeries.derivative k _ = _ * (_ * LaurentSeries.derivative k _) at h
  rwa [derivative_X, mul_one] at h

variable (T : k⸨X⸩) (hT : 0 < T.order)

theorem derivative_embed_single (j : ℤ) (c : k) :
    LaurentSeries.derivative k (embed T hT (single j c)) =
      embed T hT (LaurentSeries.derivative k (single j c)) * LaurentSeries.derivative k T := by
  have he : single j c = C c * (single 1 1 : k⸨X⸩)^j := by
    rw [← RatFunc.single_zpow, C_apply, single_mul_single, zero_add, mul_one]
  rw [embed_single, he, LaurentSupport.derivative_mul, LaurentSupport.derivative_mul,
    LaurentSupport.derivative_C_zero, derivative_zpow, derivative_zpow, derivative_X]
  simp only [map_add, map_mul, map_intCast, map_zpow₀, embed_X, embed_C, map_zero, map_one]
  ring

private theorem chain_bound (x : k⸨X⸩) (r : ℤ) (hx : AtLeast r x) :
    AtLeast (T.order*r - 1)
      (LaurentSeries.derivative k (embed T hT x) -
        embed T hT (LaurentSeries.derivative k x) * LaurentSeries.derivative k T) := by
  apply (hx.substitute T hT).derivative.sub
  rw [show T.order * r - 1 = T.order * (r-1) + (T.order - 1) by ring]
  exact (hx.derivative.substitute T hT).mul (AtLeast.of_order T).derivative

/-- The chain rule for substitution in any Laurent series. -/
theorem derivative_embed (x : k⸨X⸩) :
    LaurentSeries.derivative k (embed T hT x) =
      embed T hT (LaurentSeries.derivative k x) * LaurentSeries.derivative k T := by
  ext j
  let r := max 0 (j+2)
  have hr : j < T.order*r - 1 := by
    have h : 1 ≤ T.order := by omega
    have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ r by omega)
    rw [one_mul] at hm
    omega
  have hx : AtLeast r (x - truncLT r x) := by
    apply AtLeast.of_coeff
    intro i hi
    rw [coeff_sub, HahnSeries.coeff_truncLT, if_pos hi, sub_self]
  have htrunc : LaurentSeries.derivative k (embed T hT (truncLT r x)) =
      embed T hT (LaurentSeries.derivative k (truncLT r x)) * LaurentSeries.derivative k T := by
    simp only [trunc_sum, map_sum, Finset.sum_mul, derivative_embed_single]
  have h := (chain_bound T hT _ r hx).coeff j hr
  rwa [map_sub, map_sub, map_sub, map_sub, sub_mul, htrunc,
    sub_sub_sub_cancel_right, coeff_sub, sub_eq_zero] at h

end
end GL3LLC.LaurentEmbedding
