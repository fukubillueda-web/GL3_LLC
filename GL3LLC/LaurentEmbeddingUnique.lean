import GL3LLC.LaurentEmbedding

/-!
# Uniqueness of a Laurent substitution

A map that fixes the constants and scales orders by the order of
the new parameter agrees with substitution on finite Laurent sums.
Each coefficient is detected on one such truncation.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.LaurentEmbedding

variable {k : Type*} [Field k]

theorem eq_embed (T : k⸨X⸩) (hT : 0 < T.order) (f : k⸨X⸩ →+* k⸨X⸩)
    (hc : ∀ c : k, f (C c) = C c) (hx : f (single 1 1) = T)
    (ho : ∀ x : k⸨X⸩, (f x).order = T.order * x.order)
    (x : k⸨X⸩) : f x = embed T hT x := by
  have ht (z : k⸨X⸩) : (f z).orderTop = (embed T hT z).orderTop := by
    by_cases hz : z = 0
    · simp [hz]
    rw [← order_eq_orderTop_of_ne_zero ((map_ne_zero f).mpr hz),
      ← order_eq_orderTop_of_ne_zero ((map_ne_zero _).mpr hz),ho,embed_order]
  have hs (j : ℤ) (c : k) : f (single j c) = C c * T ^ j := by
    have h : (single j c : k⸨X⸩) = C c * single j 1 := by
      rw [C_apply,single_mul_single,zero_add,mul_one]
    rw [h,RatFunc.single_zpow,map_mul,hc,map_zpow₀,hx]
  ext i
  let j := max 0 i + 1
  have hi : i < T.order * j := by
    have hj : 0 ≤ j := by unfold j; omega
    exact lt_of_lt_of_le (show i < j by unfold j; omega)
      (le_mul_of_one_le_left hj (show 1 ≤ T.order by omega))
  have he : f (truncLT j x) = embed T hT (truncLT j x) := by
    rw [embed_trunc,trunc_sum,map_sum]
    exact Finset.sum_congr rfl fun d _ => hs d _
  have hz : (f x - f (truncLT j x)).coeff i = 0 := by
    apply coeff_eq_zero_of_lt_orderTop
    rw [← map_sub,ht,map_sub]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hi) (embed_trunc_bound T hT x j)
  rw [coeff_sub,sub_eq_zero,he,embed_trunc,coeff_sum] at hz
  exact hz.trans (embed_coeff T hT x j i hi).symm

end GL3LLC.LaurentEmbedding
