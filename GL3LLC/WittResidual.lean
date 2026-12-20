import GL3LLC.WittLast

/-!
# The residual Witt vector at the critical normalization

The last-coordinate change kills the term of weight m in the
differential. Among the lower coordinates, the largest nonzero weight
is divisible by three, so its contribution cannot be cancelled by a
last-coordinate derivative. Above that weight a nonzero last coordinate
must still occur at an exponent prime to three.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.WittPolar

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

/-- The coefficient β at the critical normalization, u D(a) / m. -/
def critical (a : Vector k n) (m : ℕ) : k⸨X⸩ := single 1 1 * D a / (m : k⸨X⸩)

theorem critical_coeff (a : Vector k n) (m : ℕ) (j : ℤ) :
    (critical a m).coeff j = (D a).coeff (j-1) / (m : k) := by
  rw [critical, div_eq_mul_inv, ← single_zero_natCast, inv_single, neg_zero,
    coeff_mul_single_zero, coeff_single_mul, one_mul, div_eq_mul_inv]

theorem D_critical_coeff (a : Vector k n) (m : ℕ) (j : ℤ) :
    (D (a + last n (critical a m))).coeff (j - 1) =
      (1 + (j : k) / m) * (D a).coeff (j - 1) := by
  rw [D_add_last, coeff_add, LaurentSupport.derivative_coeff, sub_add_cancel,
    Int.cast_sub, Int.cast_one, sub_add_cancel, critical_coeff]
  ring

/-- Coordinates strictly below the last one. -/
def lower (n : ℕ) : Finset (Fin (n+1)) := Finset.univ.erase (Fin.last n)

@[simp] theorem mem_lower (i : Fin (n+1)) : i ∈ lower n ↔ i ≠ Fin.last n := by
  simp [lower]

def lowerWeight (a : Vector k n) : ℕ := (lower n).sup (termWeight a)

def lowerD (a : Vector k n) : k⸨X⸩ := ∑ i ∈ lower n, term a i

theorem D_split (a : Vector k n) :
    D a = lowerD a + LaurentSeries.derivative k (a.coeff (Fin.last n)) := by
  rw [D_eq_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last n)), term_last]
  rfl

theorem lowerWeight_le (a : Vector k n) : lowerWeight a ≤ weight a :=
  Finset.sup_mono (Finset.subset_univ _)

theorem lowerWeight_dvd (a : Vector k n) : 3 ∣ lowerWeight a := by
  by_cases h : (lower n).Nonempty
  · obtain ⟨i,hi,he⟩ := (lower n).exists_mem_eq_sup h (termWeight a)
    have hl : i.val < n := by_contra fun hn => (mem_lower i).mp hi (Fin.eq_last_of_not_lt hn)
    rw [lowerWeight, he, termWeight]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  · simp [lowerWeight, Finset.not_nonempty_iff_eq_empty.mp h]

@[simp] theorem lowerWeight_add_last (a : Vector k n) (x : k⸨X⸩) :
    lowerWeight (a + last n x) = lowerWeight a := by
  apply Finset.sup_congr rfl
  intro i hi
  rw [termWeight, termWeight, add_last_coeff_of_ne a x i ((mem_lower i).mp hi)]

@[simp] theorem lowerD_add_last (a : Vector k n) (x : k⸨X⸩) :
    lowerD (a + last n x) = lowerD a := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [term, term, add_last_coeff_of_ne a x i ((mem_lower i).mp hi)]

theorem lowerD_coeff_zero (a : Vector k n) (j : ℤ) (hj : j < -(lowerWeight a : ℤ)) :
    (lowerD a).coeff (j-1) = 0 :=
  sum_coeff_zero a _ _ (sub_lt_sub_right hj 1)

theorem lowerD_zero (a : Vector k n) (ha : Standard a) (h : lowerWeight a = 0) :
    lowerD a = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply term_of_zero
  by_contra hi'
  have hle : termWeight a i ≤ lowerWeight a := Finset.le_sup hi
  have hpos := termWeight_pos a ha i hi'
  omega

theorem residual_last_coeff (a : Vector k n) (m : ℕ) (j : ℤ)
    (hj : (lowerD a).coeff (j-1) = 0) :
    ((a + last n (critical a m)).coeff (Fin.last n)).coeff j =
      (1 + (j : k) / m) * (a.coeff (Fin.last n)).coeff j := by
  rw [add_last_coeff_last, coeff_add, critical_coeff, D_split, coeff_add, hj,
    LaurentSupport.derivative_coeff, sub_add_cancel, Int.cast_sub, Int.cast_one, sub_add_cancel]
  ring

theorem residual_weight_pos (a : Vector k n) (m : ℕ) (ha : Standard a)
    (hne : a + last n (critical a m) ≠ 0) : 0 < weight (a + last n (critical a m)) := by
  let b := a + last n (critical a m)
  have hle := lowerWeight_le b
  have he : lowerWeight b = lowerWeight a := lowerWeight_add_last a _
  by_contra! hw
  change weight b ≤ 0 at hw
  have hzero := lowerD_zero a ha (by omega)
  obtain ⟨i,hi⟩ := exists_nonzero b hne
  have hiw : termWeight b i ≤ 0 := (termWeight_le b i).trans hw
  by_cases hil : i = Fin.last n
  · subst i
    let j := (b.coeff (Fin.last n)).order
    have hj : 0 ≤ j := by
      rw [termWeight, Fin.val_last, Nat.sub_self, pow_zero, one_mul, Int.toNat_le] at hiw
      unfold j
      omega
    have hc : (a.coeff (Fin.last n)).coeff j = 0 :=
      by_contra fun h => (not_lt.mpr hj) (ha _ _ h).1
    have hn : (b.coeff (Fin.last n)).coeff j ≠ 0 := mt coeff_order_eq_zero.mp hi
    unfold b at hn
    rw [residual_last_coeff a m j (by rw [hzero,coeff_zero]), hc, mul_zero] at hn
    exact hn rfl
  · have hp : Polar (b.coeff i) := by
      unfold b
      rw [add_last_coeff_of_ne _ _ _ hil]
      exact ha i
    have hneg := hp.order_neg hi
    exact (not_lt.mpr hiw) (Nat.mul_pos (by positivity) (by omega))

theorem order_last_of_lowerWeight_lt (a : Vector k n) (h : lowerWeight a < weight a) :
    (a.coeff (Fin.last n)).order = -(weight a : ℤ) := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (termWeight a)
  have hh : weight a = termWeight a i := hi
  have hil : i = Fin.last n := by
    by_contra hn
    have hle : termWeight a i ≤ lowerWeight a := Finset.le_sup ((mem_lower i).mpr hn)
    omega
  rw [hil, termWeight, Fin.val_last, Nat.sub_self, pow_zero, one_mul] at hh
  omega

theorem order_D_of_leading (a : Vector k n)
    (hlead : (D a).coeff (-(weight a : ℤ) - 1) ≠ 0) :
    (D a).order = -(weight a : ℤ) - 1 := by
  refine le_antisymm (order_le_of_coeff_ne_zero hlead) ?_
  by_contra! h
  have hd := D_coeff_zero (weight a) a ((fil_iff_weight_le _ _).mpr le_rfl) _ h
  exact hlead (by rw [coeff_order_eq_zero.mp hd, coeff_zero])

@[simp] theorem weight_zero : weight (0 : Vector k n) = 0 := by simp [weight,termWeight]

theorem ne_zero_of_weight_pos (a : Vector k n) (h : 0 < weight a) : a ≠ 0 := by
  intro hz
  rw [hz, weight_zero] at h
  exact lt_irrefl _ h

variable [CharP k 3]

theorem critical_ne_zero (a : Vector k n) (m : ℕ) (ha : Standard a)
    (hm : m = weight a) (hpos : 0 < m) (hp : ¬ 3 ∣ m) :
    critical a m ≠ 0 := by
  have hne := ne_zero_of_weight_pos a (hm ▸ hpos)
  have hmk : (m : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 3 m).mp hp
  rw [critical, ← single_zero_natCast]
  exact div_ne_zero (mul_ne_zero (single_ne_zero one_ne_zero) (D_ne_zero a ha hne))
    (single_ne_zero hmk)

theorem order_critical (a : Vector k n) (m : ℕ) (ha : Standard a)
    (hm : m = weight a) (hpos : 0 < m) (hp : ¬ 3 ∣ m) :
    (critical a m).order = -(m : ℤ) := by
  have hne := ne_zero_of_weight_pos a (hm ▸ hpos)
  have hmk : (m : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 3 m).mp hp
  have hu : (m : k⸨X⸩) ≠ 0 := single_ne_zero hmk
  have h := order_mul (critical_ne_zero a m ha hm hpos hp) hu
  rw [critical, div_mul_cancel₀ _ hu, order_mul (single_ne_zero one_ne_zero) (D_ne_zero a ha hne),
    order_single one_ne_zero, order_D a ha hne, ← single_zero_natCast, order_single hmk] at h
  rw [critical, ← single_zero_natCast]
  omega

/-- If the lower coordinates reach the residual weight, their leading
term survives because the last derivative vanishes at that exponent. -/
theorem residual_leading_of_eq (a : Vector k n) (m : ℕ) (ha : Standard a)
    (hp : 0 < lowerWeight a) :
    (D (a + last n (critical a m))).coeff (-(lowerWeight a : ℤ) - 1) ≠ 0 := by
  have hd := (CharP.cast_eq_zero_iff k 3 _).mpr (lowerWeight_dvd a)
  rw [D_split, lowerD_add_last, coeff_add, LaurentSupport.derivative_coeff,
    Int.cast_sub, Int.cast_one, sub_add_cancel, Int.cast_neg, Int.cast_natCast,
    hd, neg_zero, zero_mul, add_zero]
  exact sum_leading_ne_zero a ha (lower n) hp

/-- Above the lower weights the last coordinate is obtained by scaling
each old coefficient. Its leading exponent is therefore prime to three. -/
theorem residual_leading_of_lt (a : Vector k n) (m : ℕ) (ha : Standard a)
    (hlt : lowerWeight a < weight (a + last n (critical a m))) :
    (D (a + last n (critical a m))).coeff (-(weight (a + last n (critical a m)) : ℤ) - 1) ≠ 0 := by
  let b := a + last n (critical a m)
  let j := -(weight b : ℤ)
  have hlow : (lowerD a).coeff (j-1) = 0 := lowerD_coeff_zero a j (by
    change lowerWeight a < weight b at hlt
    unfold j
    omega)
  have hb : lowerWeight b < weight b := by
    rw [show lowerWeight b = lowerWeight a from lowerWeight_add_last a _]
    exact hlt
  have ho : (b.coeff (Fin.last n)).order = j := order_last_of_lowerWeight_lt b hb
  have hf : (b.coeff (Fin.last n)).coeff j ≠ 0 := by
    rw [← ho, Ne, coeff_order_eq_zero]
    intro h
    rw [h, order_zero] at ho
    unfold j at ho
    omega
  have hc : (a.coeff (Fin.last n)).coeff j ≠ 0 := by
    have he := residual_last_coeff a m j hlow
    exact right_ne_zero_of_mul (he ▸ hf : (1 + (j : k) / m) * (a.coeff (Fin.last n)).coeff j ≠ 0)
  have hj : (j : k) ≠ 0 := by
    intro h
    exact (ha _ j hc).2 (by simpa only [Nat.cast_ofNat] using (CharP.intCast_eq_zero_iff k 3 j).mp h)
  change (D b).coeff (j-1) ≠ 0
  have he : lowerD b = lowerD a := lowerD_add_last a _
  rw [D_split, he, coeff_add, hlow, zero_add, LaurentSupport.derivative_coeff,
    sub_add_cancel, Int.cast_sub, Int.cast_one, sub_add_cancel]
  exact mul_ne_zero hj hf

theorem residual_leading (a : Vector k n) (m : ℕ) (ha : Standard a)
    (hne : a + last n (critical a m) ≠ 0) :
    (D (a + last n (critical a m))).coeff (-(weight (a + last n (critical a m)) : ℤ) - 1) ≠ 0 := by
  have hle := lowerWeight_le (a + last n (critical a m))
  rw [lowerWeight_add_last] at hle
  rcases hle.eq_or_lt with he | hlt
  · have hp := residual_weight_pos a m ha hne
    rw [← he] at hp ⊢
    exact residual_leading_of_eq a m ha hp
  exact residual_leading_of_lt a m ha hlt

/-- The critical change removes the leading pole at weight m. -/
theorem residual_weight_lt (a : Vector k n) (m : ℕ) (ha : Standard a)
    (hm : m = weight a) (hpos : 0 < m) (hp : ¬ 3 ∣ m) :
    weight (a + last n (critical a m)) < m := by
  by_cases hne : a + last n (critical a m) = 0
  · rw [hne, weight_zero]
    exact hpos
  have h := residual_leading a m ha hne
  rw [D_critical_coeff] at h
  by_contra! hge
  rcases hge.eq_or_lt with he | hg
  · have hmk : (m : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 3 m).mp hp
    rw [← he, Int.cast_neg, Int.cast_natCast, neg_div, div_self hmk, add_neg_cancel, zero_mul] at h
    exact h rfl
  have hz := D_coeff_zero m a ((fil_iff_weight_le _ _).mpr hm.ge)
    (-(weight (a + last n (critical a m)) : ℤ) - 1) (by omega)
  exact h (by rw [hz, mul_zero])

/-- The residual vector is either zero or lies in filtration j with
differential of exact pole order j+1, for some 0 < j < m. -/
theorem residual (a : Vector k n) (m : ℕ) (ha : Standard a)
    (hm : m = weight a) (hpos : 0 < m) (hp : ¬ 3 ∣ m) :
    let b := a + last n (critical a m)
    (D b = 0 ∧ b = 0) ∨
      ∃ j : ℕ, 0 < j ∧ j < m ∧ Fil j b ∧ D b ≠ 0 ∧ (D b).order = -(j : ℤ) - 1 := by
  let b := a + last n (critical a m)
  by_cases h : b = 0
  · exact Or.inl ⟨by change D b = 0; rw [h, D_zero], h⟩
  have hl := residual_leading a m ha h
  have hlt := residual_weight_lt a m ha hm hpos hp
  have hne : D b ≠ 0 := by
    intro hz
    apply hl
    change (D b).coeff _ = _
    rw [hz, coeff_zero]
  exact Or.inr ⟨weight b, residual_weight_pos a m ha h, hlt,
    (fil_iff_weight_le _ _).mpr le_rfl, hne, order_D_of_leading b hl⟩

end
end GL3LLC.WittPolar
