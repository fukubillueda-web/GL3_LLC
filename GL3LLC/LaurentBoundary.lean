import GL3LLC.LaurentSupport

/-!
# The Laurent boundary and the residue pairing

Projecting onto integral powers defines a finite sum across the boundary
between negative and nonnegative powers. Its antisymmetric part is the
residue of the differential pairing.
-/

open scoped LaurentSeries PowerSeries

namespace GL3LLC.LaurentBoundary

open HahnSeries

noncomputable section

variable {k : Type} [Field k]

private theorem nonnegativePart_coeff (x : k⸨X⸩) (i : ℤ) :
    (LaurentSupport.nonnegativePart x : k⸨X⸩).coeff i =
      if 0 ≤ i then x.coeff i else 0 := by
  rw [PowerSeries.coeff_coe, LaurentSupport.coeff_nonnegativePart]
  by_cases hi : 0 ≤ i
  · rw [if_neg (not_lt.mpr hi), if_pos hi, Int.natAbs_of_nonneg hi]
  rw [if_pos (lt_of_not_ge hi), if_neg hi]

/-- Projection onto the nonnegative powers of the Laurent parameter. -/
def proj (k : Type) [Field k] : k⸨X⸩ →ₗ[k] k⸨X⸩ where
  toFun x := LaurentSupport.nonnegativePart x
  map_add' x y := by
    ext i
    rw [nonnegativePart_coeff, coeff_add, coeff_add, nonnegativePart_coeff,
      nonnegativePart_coeff]
    split <;> simp
  map_smul' c x := by
    ext i
    rw [nonnegativePart_coeff, coeff_smul, coeff_smul, nonnegativePart_coeff]
    split <;> simp

theorem proj_apply (x : k⸨X⸩) : proj k x = (LaurentSupport.nonnegativePart x : k⸨X⸩) := rfl

theorem proj_coeff (x : k⸨X⸩) (i : ℤ) :
    (proj k x).coeff i = if 0 ≤ i then x.coeff i else 0 := nonnegativePart_coeff _ _

theorem proj_integral (x : k⸨X⸩) : 0 ≤ (proj k x).orderTop := by
  rw [le_orderTop_iff_forall]
  intro i hi
  have h : i < 0 := by exact_mod_cast hi
  rw [proj_coeff, if_neg (not_le.mpr h)]

theorem proj_eq_self (x : k⸨X⸩) (hx : 0 ≤ x.orderTop) : proj k x = x := by
  ext i
  rw [proj_coeff]
  split
  · rfl
  · next hi =>
    have h : (i : WithTop ℤ) < 0 := by exact_mod_cast lt_of_not_ge hi
    exact (coeff_eq_zero_of_lt_orderTop (h.trans_le hx)).symm

@[simp] theorem proj_idem (x : k⸨X⸩) : proj k (proj k x) = proj k x :=
  proj_eq_self _ (proj_integral _)

theorem proj_single (i : ℤ) (a : k) :
    proj k (single i a) = if 0 ≤ i then single i a else 0 := by
  ext j
  by_cases h : j = i
  · subst j
    rw [proj_coeff]
    split <;> simp
  rw [proj_coeff, coeff_single_of_ne h]
  split_ifs <;> simp [coeff_single_of_ne h]

theorem integral_mul {x y : k⸨X⸩} (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    0 ≤ (x*y).orderTop := by
  exact (add_nonneg hx hy).trans orderTop_add_le_mul

theorem integral_derivative {x : k⸨X⸩} (hx : 0 ≤ x.orderTop) :
    0 ≤ (LaurentSeries.derivative k x).orderTop := by
  rw [le_orderTop_iff_forall]
  intro i hi
  have h : i < 0 := by exact_mod_cast hi
  rw [LaurentSupport.derivative_coeff]
  rcases (show i + 1 ≤ 0 by omega).eq_or_lt with he | hlt
  · rw [← Int.cast_one, ← Int.cast_add, he, Int.cast_zero, zero_mul]
  · have h' : (↑(i + 1) : WithTop ℤ) < 0 := by exact_mod_cast hlt
    rw [coeff_eq_zero_of_lt_orderTop (h'.trans_le hx), mul_zero]

/-- Any bound on the pole order gives a finite monomial expansion of
the negative part. -/
theorem negative_eq_sum (x : k⸨X⸩) (N : ℕ) (hx : (↑(-(N : ℤ)) : WithTop ℤ) ≤ x.orderTop) :
    x - proj k x = ∑ j ∈ Finset.range N,
      x.coeff (-(j : ℤ) - 1) • HahnSeries.single (-(j : ℤ) - 1) 1 := by
  ext i
  rw [coeff_sub, proj_coeff, coeff_sum]
  simp only [coeff_smul, smul_eq_mul]
  split
  · next hi =>
    rw [sub_self]
    exact (Finset.sum_eq_zero fun j _ => by rw [coeff_single_of_ne (by omega), mul_zero]).symm
  · next hi =>
    rw [sub_zero]
    by_cases h : i < -(N : ℤ)
    · rw [coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr h).trans_le hx)]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [coeff_single_of_ne (by omega), mul_zero]
    · let j := (-i-1).toNat
      have hj : j ∈ Finset.range N := Finset.mem_range.mpr (by unfold j; omega)
      have he : -(j : ℤ) - 1 = i := by unfold j; omega
      rw [Finset.sum_eq_single_of_mem j hj, he, coeff_single_same, mul_one]
      intro l _ hl
      rw [coeff_single_of_ne (by omega), mul_zero]

theorem pole_bound (x : k⸨X⸩) :
    (↑(-((-x.order).toNat : ℤ)) : WithTop ℤ) ≤ x.orderTop := by
  by_cases h : x = 0
  · simp [h]
  rw [← order_eq_orderTop_of_ne_zero h, WithTop.coe_le_coe]
  omega

/-- Diagonal sum for multiplication through the nonnegative projection,
tested on negative basis elements. -/
def boundary (z x : k⸨X⸩) : k :=
  ∑ j ∈ Finset.range (-x.order).toNat,
    (x * proj k (z * HahnSeries.single (-(j : ℤ) - 1) 1)).coeff (-(j : ℤ) - 1)

private theorem negative_mul_coeff (x y : k⸨X⸩) (i : ℤ) (hi : i < 0)
    (hy : 0 ≤ y.orderTop) :
    (x * y).coeff i = ∑ j ∈ Finset.range (-x.order).toNat,
      x.coeff (-(j : ℤ) - 1) * y.coeff (i - (-(j : ℤ) - 1)) := by
  have h : (proj k x * y).coeff i = 0 :=
    coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi)
      (integral_mul (proj_integral x) hy))
  have he : (x * y).coeff i = ((x - proj k x) * y).coeff i := by
    rw [sub_mul, coeff_sub, h, sub_zero]
  rw [he, negative_eq_sum x _ (pole_bound x), Finset.sum_mul, coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← single_zero_mul_eq_smul, single_mul_single, zero_add, mul_one, coeff_single_mul]

private theorem diagonal (z x : k⸨X⸩) (j : ℕ) :
    (x * proj k (z * single (-(j : ℤ) - 1) 1)).coeff (-(j : ℤ) - 1) =
      ∑ i ∈ Finset.range (-x.order).toNat, if j ≤ i then
        x.coeff (-(i : ℤ) - 1) * z.coeff ((i : ℤ) + 1) else 0 := by
  rw [negative_mul_coeff _ _ _ (by omega) (proj_integral _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [proj_coeff, coeff_mul_single, mul_one,
    show -(j : ℤ) - 1 - (-(i : ℤ) - 1) - (-(j : ℤ) - 1) = (i : ℤ) + 1 by omega]
  by_cases h : j ≤ i
  · rw [if_pos h, if_pos (by omega)]
  rw [if_neg h, if_neg (by omega), mul_zero]

/-- The pole at index `-i-1` crosses the boundary for exactly `i+1`
negative test vectors. -/
theorem boundary_eq_sum (z x : k⸨X⸩) :
    boundary z x = ∑ i ∈ Finset.range (-x.order).toNat,
      ((i : k) + 1) * (x.coeff (-(i : ℤ) - 1) * z.coeff ((i : ℤ) + 1)) := by
  unfold boundary
  simp_rw [diagonal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (Finset.range (-x.order).toNat).filter (fun j => j ≤ i) = Finset.range (i+1) := by
    rw [Finset.mem_range] at hi
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, he, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

/-- The second input contributes its negative part, and only strictly
positive coefficients of the first input are needed. -/
private theorem boundary_via (z x w : k⸨X⸩)
    (hw : ∀ i : ℤ, 0 < i → w.coeff i = z.coeff i) :
    boundary z x = LaurentSupport.residue ((x - proj k x) * LaurentSeries.derivative k w) := by
  rw [boundary_eq_sum, LaurentSupport.residue, negative_eq_sum x _ (pole_bound x),
    Finset.sum_mul, coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← single_zero_mul_eq_smul, single_mul_single, zero_add, mul_one, coeff_single_mul,
    show -1 - (-(i : ℤ) - 1) = i by omega, LaurentSupport.derivative_coeff,
    Int.cast_natCast, hw _ (by omega)]
  ring

theorem boundary_eq_residue (z x : k⸨X⸩) :
    boundary z x = LaurentSupport.residue ((x - proj k x) * LaurentSeries.derivative k z) :=
  boundary_via z x z (fun _ _ => rfl)

/-- The antisymmetric boundary is the ordinary Laurent residue pairing. -/
theorem boundary_sub (z x : k⸨X⸩) :
    boundary x z - boundary z x = LaurentSupport.residue (z * LaurentSeries.derivative k x) := by
  have hp : ∀ i : ℤ, 0 < i → (proj k z).coeff i = z.coeff i := by
    intro i hi
    rw [proj_coeff, if_pos hi.le]
  have hi : (proj k x * LaurentSeries.derivative k (proj k z)).coeff (-1) = 0 :=
    coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast (show (-1 : ℤ) < 0 by decide))
      (integral_mul (proj_integral x) (integral_derivative (proj_integral z))))
  have hd := LaurentSupport.residue_derivative_zero (x * proj k z)
  rw [LaurentSupport.derivative_mul, LaurentSupport.residue, coeff_add] at hd
  rw [boundary_eq_residue x z, boundary_via z x (proj k z) hp]
  simp only [LaurentSupport.residue, sub_mul, coeff_sub, hi, sub_zero]
  linear_combination -hd

/-- Once the cutoff reaches the pole order all additional terms vanish. -/
theorem boundary_eq_of_bound (z x : k⸨X⸩) (N : ℕ)
    (hx : (↑(-(N : ℤ)) : WithTop ℤ) ≤ x.orderTop) :
    boundary z x = ∑ j ∈ Finset.range N,
      (x * proj k (z * single (-(j : ℤ) - 1) 1)).coeff (-(j : ℤ) - 1) := by
  have hN : (-x.order).toNat ≤ N := by
    by_cases hx0 : x = 0
    · simp [hx0]
    rw [← order_eq_orderTop_of_ne_zero hx0, WithTop.coe_le_coe] at hx
    omega
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j _ hj
  rw [Finset.mem_range] at hj
  rw [diagonal]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [if_neg (by omega)]

end

end GL3LLC.LaurentBoundary
