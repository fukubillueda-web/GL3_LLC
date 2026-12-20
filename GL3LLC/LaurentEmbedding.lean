import GL3LLC.LaurentSupport
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Substitution of a parameter of positive order in a Laurent field

Use power series substitution on the integral part and localize at the
powers of X. The resulting embedding multiplies orders by the order of
the chosen parameter. Its coefficients up to any given precision depend
on only a finite interval of source coefficients.
-/

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace GL3LLC.LaurentEmbedding

open LaurentSupport

noncomputable section

variable {k : Type*} [Field k] (T : k⸨X⸩) (hT : 0 < T.order)

include hT in
theorem parameter_ne_zero : T ≠ 0 := by
  intro h
  rw [h, order_zero] at hT
  exact lt_irrefl _ hT

include hT in
theorem integral_parameter : (nonnegativePart T : k⸨X⸩) = T := by
  have h : truncLT 0 T = 0 := by
    ext i
    rw [HahnSeries.coeff_truncLT, coeff_zero]
    split
    · exact coeff_eq_zero_of_lt_order (by omega)
    · rfl
  simpa only [h, zero_add] using trunc_add_nonnegative T

include hT in
theorem parameter_constant : PowerSeries.constantCoeff (nonnegativePart T) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_nonnegativePart, Nat.cast_zero]
  exact coeff_eq_zero_of_lt_order hT

include hT in
theorem parameter_subst : PowerSeries.HasSubst (nonnegativePart T) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (parameter_constant T hT)

private def powerSub : k⟦X⟧ →+* k⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ k).comp
    (PowerSeries.substAlgHom (R := k) (parameter_subst T hT)).toRingHom

private theorem powerSub_eq (f : k⟦X⟧) :
    powerSub T hT f = (PowerSeries.subst (nonnegativePart T) f : k⟦X⟧) := by
  rw [powerSub, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    PowerSeries.coe_substAlgHom]

private theorem powerSub_X : powerSub T hT PowerSeries.X = T := by
  rw [powerSub_eq, PowerSeries.subst_X (parameter_subst T hT), integral_parameter T hT]

private theorem powerSub_C (c : k) : powerSub T hT (PowerSeries.C c) = C c := by
  rw [powerSub_eq, PowerSeries.subst_C]
  exact ofPowerSeries_C c

private theorem powerSub_X_unit : IsUnit (powerSub T hT PowerSeries.X) :=
  (powerSub_X T hT).symm ▸ isUnit_iff_ne_zero.mpr (parameter_ne_zero T hT)

/-- Substitution of T for the Laurent parameter. -/
def embed : k⸨X⸩ →ₐ[k] k⸨X⸩ :=
  { IsLocalization.Away.lift PowerSeries.X (powerSub_X_unit T hT) with
    commutes' := by
      intro c
      change IsLocalization.Away.lift PowerSeries.X (powerSub_X_unit T hT)
        (algebraMap k k⸨X⸩ c) = _
      rw [LaurentSeries.algebraMap_apply, ← ofPowerSeries_C]
      exact (IsLocalization.Away.lift_eq PowerSeries.X (powerSub_X_unit T hT)
        (PowerSeries.C c)).trans ((powerSub_C T hT c).trans (ofPowerSeries_C c).symm) }

theorem embed_powerSeries (f : k⟦X⟧) :
    embed T hT (f : k⸨X⸩) = (PowerSeries.subst (nonnegativePart T) f : k⟦X⟧) :=
  (IsLocalization.Away.lift_eq (S := k⸨X⸩) PowerSeries.X (powerSub_X_unit T hT) f).trans
    (powerSub_eq T hT f)

@[simp] theorem embed_X : embed T hT (single 1 1) = T := by
  rw [← ofPowerSeries_X, embed_powerSeries, PowerSeries.subst_X (parameter_subst T hT),
    integral_parameter T hT]

@[simp] theorem embed_C (c : k) : embed T hT (C c) = C c := by
  rw [← LaurentSeries.algebraMap_apply, AlgHom.commutes]

theorem embed_single (j : ℤ) (c : k) :
    embed T hT (single j c) = C c * T ^ j := by
  have he : single j c = C c * (single j 1 : k⸨X⸩) := by
    rw [C_apply, single_mul_single, zero_add, mul_one]
  rw [he, RatFunc.single_zpow, map_mul, embed_C, map_zpow₀, embed_X]

include hT in
theorem subst_constant (f : k⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.subst (nonnegativePart T) f : k⟦X⟧) =
      PowerSeries.constantCoeff f := by
  have h := parameter_subst T hT
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f, PowerSeries.subst_add h,
    PowerSeries.subst_mul h, PowerSeries.subst_X h, PowerSeries.subst_C]
  change PowerSeries.constantCoeff (nonnegativePart T * (_ : k⟦X⟧) +
    PowerSeries.C (PowerSeries.constantCoeff f)) = _
  rw [map_add, map_mul, parameter_constant T hT, zero_mul, zero_add, PowerSeries.constantCoeff_C]

theorem embed_integral (f : k⟦X⟧) : 0 ≤ (embed T hT (f : k⸨X⸩)).order := by
  rw [embed_powerSeries, ← zero_le_orderTop_iff, le_orderTop_iff_forall]
  intro i hi
  rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at hi
  rw [PowerSeries.coeff_coe, if_pos hi]

theorem embed_powerSeries_coeff_zero (f : k⟦X⟧) :
    (embed T hT (f : k⸨X⸩)).coeff 0 = PowerSeries.constantCoeff f := by
  rw [embed_powerSeries, PowerSeries.coeff_coe, if_neg (lt_irrefl _),
    Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, subst_constant T hT]

theorem embed_powerSeriesPart_coeff (x : k⸨X⸩) :
    (embed T hT (x.powerSeriesPart : k⸨X⸩)).coeff 0 = x.coeff x.order := by
  rw [embed_powerSeries_coeff_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]

theorem embed_powerSeriesPart_order (x : k⸨X⸩) (hx : x ≠ 0) :
    (embed T hT (x.powerSeriesPart : k⸨X⸩)).order = 0 := by
  refine le_antisymm (order_le_of_coeff_ne_zero ?_) (embed_integral T hT x.powerSeriesPart)
  rwa [embed_powerSeriesPart_coeff, Ne, coeff_order_eq_zero]

theorem order_zpow (x : k⸨X⸩) (hx : x ≠ 0) (r : ℤ) :
    (x ^ r).order = x.order * r := by
  cases r with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, order_pow, nsmul_eq_mul, mul_comm]
  | negSucc n =>
    have h := order_mul (pow_ne_zero (n+1) hx) (inv_ne_zero (pow_ne_zero (n+1) hx))
    rw [mul_inv_cancel₀ (pow_ne_zero _ hx), order_one, order_pow, nsmul_eq_mul] at h
    rw [zpow_negSucc, Int.negSucc_eq, mul_neg, mul_comm x.order, ← Nat.cast_succ]
    exact neg_eq_of_add_eq_zero_right h.symm |>.symm

theorem embed_expansion (x : k⸨X⸩) :
    embed T hT x = T ^ x.order * embed T hT (x.powerSeriesPart : k⸨X⸩) := by
  conv_lhs => rw [← x.single_order_mul_powerSeriesPart, map_mul, embed_single, C_one, one_mul]

/-- The embedding scales all Laurent orders, with the convention that
the order of zero is zero on both sides. -/
theorem embed_order (x : k⸨X⸩) : (embed T hT x).order = T.order * x.order := by
  by_cases hx : x = 0
  · simp [hx]
  have he : embed T hT (x.powerSeriesPart : k⸨X⸩) ≠ 0 := by
    intro h
    have hc := embed_powerSeriesPart_coeff T hT x
    rw [h, coeff_zero, eq_comm, coeff_order_eq_zero] at hc
    exact hx hc
  rw [embed_expansion, order_mul (zpow_ne_zero _ (parameter_ne_zero T hT)) he,
    order_zpow T (parameter_ne_zero T hT), embed_powerSeriesPart_order T hT x hx, add_zero]

theorem embed_orderTop_iff (x : k⸨X⸩) (j : ℤ) :
    (↑(T.order * j) : WithTop ℤ) ≤ (embed T hT x).orderTop ↔ (j : WithTop ℤ) ≤ x.orderTop := by
  by_cases hx : x = 0
  · simp [hx]
  have he : embed T hT x ≠ 0 := (map_ne_zero_iff _ (embed T hT).injective).mpr hx
  rw [← order_eq_orderTop_of_ne_zero he, ← order_eq_orderTop_of_ne_zero hx,
    embed_order, WithTop.coe_le_coe, WithTop.coe_le_coe, mul_le_mul_iff_right₀ hT]

theorem embed_coeff_congr (x y : k⸨X⸩) (j : ℤ)
    (hxy : ∀ d < j, x.coeff d = y.coeff d) (i : ℤ) (hi : i < T.order * j) :
    (embed T hT x).coeff i = (embed T hT y).coeff i := by
  rw [← sub_eq_zero, ← coeff_sub, ← map_sub]
  apply coeff_eq_zero_of_lt_orderTop
  apply lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hi)
  rw [embed_orderTop_iff, le_orderTop_iff_forall]
  intro d hd
  rw [coeff_sub, hxy d (WithTop.coe_lt_coe.mp hd), sub_self]

theorem embed_trunc_bound (x : k⸨X⸩) (j : ℤ) :
    (↑(T.order * j) : WithTop ℤ) ≤
      (embed T hT x - embed T hT (truncLT j x)).orderTop := by
  rw [← map_sub, embed_orderTop_iff, le_orderTop_iff_forall]
  intro d hd
  rw [coeff_sub, HahnSeries.coeff_truncLT, if_pos (WithTop.coe_lt_coe.mp hd), sub_self]

theorem trunc_sum (x : k⸨X⸩) (j : ℤ) :
    truncLT j x = ∑ i ∈ Finset.Ico x.order j, single i (x.coeff i) := by
  ext d
  rw [HahnSeries.coeff_truncLT, coeff_sum]
  by_cases hd : d ∈ Finset.Ico x.order j
  · rw [Finset.sum_eq_single_of_mem d hd, coeff_single_same,
      if_pos (Finset.mem_Ico.mp hd).2]
    intro i _ hi
    exact coeff_single_of_ne hi.symm
  rw [Finset.sum_eq_zero]
  · split
    · exact coeff_eq_zero_of_lt_order (by rw [Finset.mem_Ico] at hd; omega)
    · rfl
  intro i hi
  exact coeff_single_of_ne (show d ≠ i from fun h => hd (h ▸ hi))

theorem embed_trunc (x : k⸨X⸩) (j : ℤ) :
    embed T hT (truncLT j x) = ∑ i ∈ Finset.Ico x.order j, C (x.coeff i) * T ^ i := by
  rw [trunc_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => embed_single T hT i (x.coeff i)

theorem embed_coeff (x : k⸨X⸩) (j i : ℤ) (hi : i < T.order * j) :
    (embed T hT x).coeff i =
      ∑ d ∈ Finset.Ico x.order j, (C (x.coeff d) * T ^ d).coeff i := by
  rw [← coeff_sum, ← embed_trunc T hT]
  apply embed_coeff_congr T hT _ _ j _ i hi
  intro d hd
  rw [HahnSeries.coeff_truncLT, if_pos hd]

theorem leadingCoeff_zpow (x : k⸨X⸩) (r : ℤ) :
    (x ^ r).leadingCoeff = x.leadingCoeff ^ r := by
  let h : k⸨X⸩ →*₀ k :=
    { toFun := leadingCoeff
      map_zero' := leadingCoeff_eq_zero.mpr rfl
      map_one' := leadingCoeff_one
      map_mul' x y := leadingCoeff_mul x y }
  exact map_zpow₀ h x r

/-- The leading coefficient changes by the expected power of the
leading coefficient of the parameter. -/
theorem embed_leading (x : k⸨X⸩) :
    (embed T hT x).leadingCoeff = T.leadingCoeff ^ x.order * x.leadingCoeff := by
  by_cases hx : x = 0
  · simp [hx]
  rw [embed_expansion, leadingCoeff_mul, leadingCoeff_zpow,
    leadingCoeff_eq (x := embed T hT (x.powerSeriesPart : k⸨X⸩)),
    embed_powerSeriesPart_order T hT x hx, embed_powerSeriesPart_coeff, leadingCoeff_eq (x := x)]

end
end GL3LLC.LaurentEmbedding
