import GL3LLC.LaurentCubicBasis
import GL3LLC.LaurentDifferent
import GL3LLC.FourierUniformizer
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Ramification of Laurent parameter extensions

The order of the uniformizer's minimal-polynomial derivative equals the
order of the parameter derivative, also when the latter vanishes. This
distinguishes the purely inseparable cubic case and gives the exact
different exponent for both tame Fourier parameters.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.LaurentEmbedding.Extension

open HahnSeries Fourier WittPolar

noncomputable section

variable {k : Type} [Field k] (T : k⸨X⸩) (hT : 0 < T.order)

/-- The local field valuation agrees with the extended Laurent order. -/
theorem ord_eq_orderTop [Finite k] (x : k⸨X⸩) : ord k⸨X⸩ x = x.orderTop := by
  by_cases hx : x = 0
  · rw [hx, ord_zero, orderTop_zero]
  rw [ord_laurent hx, order_eq_orderTop_of_ne_zero hx]

theorem different_order [Finite k] :
    ord (Extension T hT) (Polynomial.aeval (uniformizer T hT : Extension T hT)
      (Polynomial.derivative (minpoly k⸨X⸩ (uniformizer T hT : Extension T hT)))) =
    ord k⸨X⸩ (LaurentSeries.derivative k T) := by
  rw [uniformizer_coe]
  let y := Polynomial.aeval (identify T hT (single 1 1))
    (Polynomial.derivative (minpoly k⸨X⸩ (identify T hT (single 1 1))))
  change ord (Extension T hT) y = _
  rw [← (identify T hT).apply_symm_apply y, order_identify,
    ord_eq_orderTop, ord_eq_orderTop]
  exact different_orderTop T hT (identify T hT) (algebraMap_apply T hT)

theorem separable_iff :
    Algebra.IsSeparable k⸨X⸩ (Extension T hT) ↔ LaurentSeries.derivative k T ≠ 0 :=
  isSeparable_iff T hT (identify T hT) (algebraMap_apply T hT)

/-- With prime degree the separable degree is either one or the full
degree. The parameter derivative decides between the two possibilities. -/
theorem purelyInseparable_iff_of_prime (hp : Nat.Prime T.order.toNat) :
    IsPurelyInseparable k⸨X⸩ (Extension T hT) ↔ LaurentSeries.derivative k T = 0 := by
  rw [isPurelyInseparable_iff_finSepDegree_eq_one]
  conv_rhs => rw [← not_ne_iff, ← separable_iff T hT, ← Field.finSepDegree_eq_finrank_iff, degree]
  have h := Field.finSepDegree_dvd_finrank k⸨X⸩ (Extension T hT)
  rw [degree, Nat.dvd_prime hp] at h
  exact ⟨fun he => by rw [he]; exact hp.ne_one.symm, fun hn => h.resolve_right hn⟩

theorem purelyInseparable_iff (h3 : T.order = 3) :
    IsPurelyInseparable k⸨X⸩ (Extension T hT) ↔ LaurentSeries.derivative k T = 0 :=
  purelyInseparable_iff_of_prime T hT (by rw [h3]; exact Nat.prime_three)

theorem purelyInseparable_of_derivative_zero (h3 : T.order = 3)
    (hd : LaurentSeries.derivative k T = 0) :
    IsPurelyInseparable k⸨X⸩ (Extension T hT) := (purelyInseparable_iff T hT h3).mpr hd

section Tame

variable [CharP k 3] (r : ℕ) (hr : T.order = (r : ℤ)) (hp : ¬ 3 ∣ r)

include hT hr hp

/-- In the prime-to-three case the leading derivative coefficient is
nonzero and all lower coefficients vanish. -/
theorem derivative_order :
    LaurentSeries.derivative k T ≠ 0 ∧ (LaurentSeries.derivative k T).order = (r : ℤ) - 1 := by
  have hc : (LaurentSeries.derivative k T).coeff ((r : ℤ) - 1) ≠ 0 := by
    rw [LaurentSupport.derivative_coeff, sub_add_cancel, Int.cast_sub, Int.cast_one,
      sub_add_cancel, Int.cast_natCast]
    apply mul_ne_zero ((CharP.cast_eq_zero_iff k 3 r).not.mpr hp)
    rw [← hr, Ne, coeff_order_eq_zero]
    exact parameter_ne_zero T hT
  have hd : LaurentSeries.derivative k T ≠ 0 := by
    intro he
    exact hc (by rw [he, coeff_zero])
  refine ⟨hd, le_antisymm (order_le_of_coeff_ne_zero hc) ?_⟩
  have hb := (AtLeast.of_order T).derivative
  rwa [AtLeast, hr, ← order_eq_orderTop_of_ne_zero hd, WithTop.coe_le_coe] at hb

theorem separable_of_tame : Algebra.IsSeparable k⸨X⸩ (Extension T hT) :=
  (separable_iff T hT).mpr (derivative_order T hT r hr hp).1

theorem derivative_ord [Finite k] :
    ord k⸨X⸩ (LaurentSeries.derivative k T) = ↑((r : ℤ) - 1) := by
  obtain ⟨hd, ho⟩ := derivative_order T hT r hr hp
  rw [ord_laurent hd, ho]

theorem different_tame [Finite k] :
    ord (Extension T hT) (Polynomial.aeval (uniformizer T hT : Extension T hT)
      (Polynomial.derivative (minpoly k⸨X⸩ (uniformizer T hT : Extension T hT)))) =
      ↑((r : ℤ) - 1) := by
  rw [different_order, derivative_ord T hT r hr hp]

end Tame

section FourierParameter

variable (m : ℕ) (c : kˣ) (hp : ¬ 3 ∣ m)

/-- Use the monomial itself below three and its reciprocal above three. -/
def tameParameter : k⸨X⸩ :=
  if m < 3 then criticalB m c else (criticalB m c)⁻¹

theorem tameParameter_order : (tameParameter m c).order = (Fourier.r m : ℤ) := by
  unfold tameParameter Fourier.r
  split
  · rw [criticalB, order_single c.ne_zero]
    omega
  rw [criticalB, inv_single, order_single (inv_ne_zero c.ne_zero)]
  omega

include hp in
theorem tameParameter_pos : 0 < (tameParameter m c).order := by
  rw [tameParameter_order]
  exact_mod_cast r_pos m hp

/-- The ambient Laurent field as an extension of the tame parameter
field via the specified substitution. -/
abbrev TameExtension (m : ℕ) (c : kˣ) (hp : ¬ 3 ∣ m) :=
  Extension (tameParameter m c) (tameParameter_pos m c hp)

/-- Recover the signed Fourier monomial from the uniformizer of the
tame base field in either range. -/
theorem tame_monomial :
    algebraMap k⸨X⸩ (TameExtension m c hp)
      (if m < 3 then single 1 1 else (single 1 1)⁻¹) =
      identify _ (tameParameter_pos m c hp) (criticalB m c) := by
  split
  · next h =>
    rw [parameter]
    congr 1
    rw [tameParameter, if_pos h]
  · next h =>
    rw [map_inv₀, parameter, ← map_inv₀]
    congr 1
    rw [tameParameter, if_neg h, inv_inv]

theorem tame_degree : Module.finrank k⸨X⸩ (TameExtension m c hp) = Fourier.r m := by
  simpa only [tameParameter_order, Int.toNat_natCast] using degree _ (tameParameter_pos m c hp)

theorem tame_ramification [Finite k] :
    ramificationIndex k⸨X⸩ (TameExtension m c hp) = Fourier.r m := by
  simpa only [tameParameter_order, Int.toNat_natCast] using
    ramification _ (tameParameter_pos m c hp)

theorem tame_residue [Finite k] :
    residueDegree k⸨X⸩ (TameExtension m c hp) = 1 :=
  residue _ _

theorem tame_separable [CharP k 3] : Algebra.IsSeparable k⸨X⸩ (TameExtension m c hp) :=
  separable_of_tame _ _ _ (tameParameter_order m c) (r_prime_to_three m hp)

theorem tame_different [Finite k] [CharP k 3] :
    let u := (uniformizer _ (tameParameter_pos m c hp) : TameExtension m c hp)
    ord (TameExtension m c hp)
      (Polynomial.aeval u (Polynomial.derivative (minpoly k⸨X⸩ u))) = ↑((Fourier.r m : ℤ) - 1) :=
  different_tame _ _ _ (tameParameter_order m c) (r_prime_to_three m hp)

end FourierParameter

end

end GL3LLC.LaurentEmbedding.Extension
