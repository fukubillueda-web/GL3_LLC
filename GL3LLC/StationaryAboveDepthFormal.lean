import GL3LLC.FormalResidue
import Mathlib.Tactic

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.StationaryAboveDepthFormal

open GL3LLC.LaurentSupport

private theorem order_inv_local
    {k : Type*} [Field k] (f : k⸨X⸩) (hf : f ≠ 0) :
    f⁻¹.order = -f.order := by
  have hi : f⁻¹ ≠ 0 := inv_ne_zero hf
  have hmul := HahnSeries.order_mul hf hi
  rw [mul_inv_cancel₀ hf] at hmul
  have hone : ((1 : k⸨X⸩).order) = 0 := by simp
  rw [hone] at hmul
  omega

private theorem order_div_local
    {k : Type*} [Field k] (f g : k⸨X⸩)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (f / g).order = f.order - g.order := by
  rw [div_eq_mul_inv, HahnSeries.order_mul hf (inv_ne_zero hg),
    order_inv_local g hg]
  omega

theorem logResidue_eq_zero_of_positive_order
    {k : Type*} [Field k] (f : k⸨X⸩)
    (hord : 0 < f.order) :
    logResidue f = 0 := by
  unfold logResidue
  exact HahnSeries.coeff_eq_zero_of_lt_order hord

theorem normalized_formal_logResidue_zero_above_depth
    {k : Type*} [Field k]
    (w d S : Int)
    (C A D P : k⸨X⸩)
    (hC0 : C ≠ 0) (hA0 : A ≠ 0) (hD0 : D ≠ 0)
    (hP0 : P ≠ 0) (h20 : (2 : k⸨X⸩) ≠ 0)
    (hC : C.order = -d)
    (hA : A.order = 0)
    (hD : D.order = w)
    (hP : P.order = -S)
    (h2ord : ((2 : k⸨X⸩).order) = 0)
    (hpos : 0 < S - w - 2 * d) :
    logResidue
        (C ^ 2 * A ^ 2 /
          ((2 : k⸨X⸩) * P * D)) = 0 := by
  have hnum0 : C ^ 2 * A ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hC0) (pow_ne_zero 2 hA0)
  have hden0 : (2 : k⸨X⸩) * P * D ≠ 0 :=
    mul_ne_zero (mul_ne_zero h20 hP0) hD0
  have hnumord :
      (C ^ 2 * A ^ 2).order = -2 * d := by
    rw [HahnSeries.order_mul (pow_ne_zero 2 hC0) (pow_ne_zero 2 hA0),
      HahnSeries.order_pow, HahnSeries.order_pow, hC, hA]
    simp [nsmul_eq_mul]
  have hdenord :
      ((2 : k⸨X⸩) * P * D).order = -S + w := by
    rw [HahnSeries.order_mul (mul_ne_zero h20 hP0) hD0,
      HahnSeries.order_mul h20 hP0, h2ord, hP, hD]
    ring
  have hord :
      (C ^ 2 * A ^ 2 /
          ((2 : k⸨X⸩) * P * D)).order =
        S - w - 2 * d := by
    rw [order_div_local _ _ hnum0 hden0, hnumord, hdenord]
    ring
  apply logResidue_eq_zero_of_positive_order
  rw [hord]
  exact hpos

end GL3LLC.StationaryAboveDepthFormal
