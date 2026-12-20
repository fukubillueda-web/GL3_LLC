import GL3LLC.LaurentEmbedding

/-!
# First-order Taylor estimates for a change of Laurent parameter

For a quotient of parameters congruent to 1 to order a, the linear
Taylor term raises the order by at least a, and the remainder by at
least 2a. Integer monomials suffice because substitution and formal
differentiation have explicit precision bounds.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.LaurentEmbedding

noncomputable section

variable {k : Type*} [Field k]


/-- Order at least r, allowing the zero series. -/
def AtLeast (r : ℤ) (x : k⸨X⸩) : Prop := (r : WithTop ℤ) ≤ x.orderTop

namespace AtLeast

variable {r s : ℤ} {x y : k⸨X⸩}

theorem zero (r : ℤ) : AtLeast r (0 : k⸨X⸩) := by simp [AtLeast]

theorem of_order (x : k⸨X⸩) : AtLeast x.order x := by
  by_cases hx : x = 0
  · exact hx.symm ▸ zero _
  exact (order_eq_orderTop_of_ne_zero hx).le

theorem weaken (hx : AtLeast r x) (h : s ≤ r) : AtLeast s x :=
  (WithTop.coe_le_coe.mpr h).trans hx

theorem add (hx : AtLeast r x) (hy : AtLeast r y) : AtLeast r (x+y) :=
  (le_min hx hy).trans min_orderTop_le_orderTop_add

theorem sub (hx : AtLeast r x) (hy : AtLeast r y) : AtLeast r (x-y) :=
  (le_min hx hy).trans min_orderTop_le_orderTop_sub

theorem mul (hx : AtLeast r x) (hy : AtLeast s y) : AtLeast (r+s) (x*y) := by
  rw [AtLeast, WithTop.coe_add, orderTop_mul]
  exact add_le_add hx hy

theorem coeff (hx : AtLeast r x) (i : ℤ) (hi : i < r) : x.coeff i = 0 :=
  coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hi).trans_le hx)

theorem of_coeff (h : ∀ i < r, x.coeff i = 0) : AtLeast r x :=
  le_orderTop_iff_forall.mpr fun i hi => h i (WithTop.coe_lt_coe.mp hi)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → k⸨X⸩}
    (h : ∀ i ∈ s, AtLeast r (f i)) : AtLeast r (∑ i ∈ s, f i) := by
  apply of_coeff
  intro j hj
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => (h i hi).coeff j hj

theorem derivative (hx : AtLeast r x) : AtLeast (r-1) (LaurentSeries.derivative k x) := by
  apply of_coeff
  intro i hi
  rw [LaurentSupport.derivative_coeff, hx.coeff _ (by omega), mul_zero]

theorem substitute (hx : AtLeast r x) (T : k⸨X⸩) (hT : 0 < T.order) :
    AtLeast (T.order * r) (embed T hT x) :=
  (embed_orderTop_iff T hT x r).mpr hx

end AtLeast

/-- The linear approximation for any integral power, including at poles. -/
theorem zpow_taylor (R : k⸨X⸩) (hR : R ≠ 0) (a : ℤ)
    (h₀ : R.orderTop = 0) (hc : AtLeast a (R-1)) (j : ℤ) :
    AtLeast a (R^j - 1) ∧ AtLeast (a+a) (R^j - 1 - (j : k⸨X⸩) * (R-1)) := by
  have h1 : AtLeast 0 R := by simp [AtLeast, h₀]
  have hi : AtLeast 0 R⁻¹ := by
    have hi' := orderTop_mul R R⁻¹
    rw [mul_inv_cancel₀ hR, orderTop_one, h₀, zero_add] at hi'
    exact (WithTop.coe_zero.trans hi').le
  induction j using Int.inductionOn' with
  | b => exact 0
  | zero => simp [AtLeast]
  | succ j _ ih =>
    constructor
    · rw [zpow_add_one₀ hR, show R^j*R-1 = (R^j-1)*R+(R-1) by ring]
      exact (show AtLeast a ((R^j-1)*R) by simpa only [add_zero] using ih.1.mul h1).add hc
    rw [zpow_add_one₀ hR, Int.cast_add, Int.cast_one,
      show R^j*R - 1 - ((j : k⸨X⸩)+1)*(R-1) =
        (R^j - 1 - (j:k⸨X⸩)*(R-1)) + (R^j-1)*(R-1) by ring]
    exact ih.2.add (ih.1.mul hc)
  | pred j _ ih =>
    have hm : AtLeast a (R^(j-1)-1) := by
      rw [zpow_sub_one₀ hR, show R^j*R⁻¹-1 = ((R^j-1)-(R-1))*R⁻¹ by
        rw [sub_sub_sub_cancel_right, sub_mul, mul_inv_cancel₀ hR]]
      simpa only [add_zero] using (ih.1.sub hc).mul hi
    refine ⟨hm, ?_⟩
    rw [Int.cast_sub, Int.cast_one,
      show R^(j-1) - 1 - ((j:k⸨X⸩)-1)*(R-1) =
        (R^j - 1 - (j:k⸨X⸩)*(R-1)) - (R^(j-1)-1)*(R-1) by
        rw [show R^j = R^(j-1)*R by rw [← zpow_add_one₀ hR, sub_add_cancel]]
        ring]
    exact ih.2.sub (hm.mul hc)

theorem euler_single (j : ℤ) (c : k) :
    single 1 1 * LaurentSeries.derivative k (single j c) =
      (j : k⸨X⸩) * single j c := by
  ext d
  rw [coeff_single_mul, LaurentSupport.derivative_coeff, sub_add_cancel,
    Int.cast_sub, Int.cast_one, sub_add_cancel, one_mul,
    ← single_zero_intCast, coeff_single_mul, sub_zero]
  by_cases h : d = j
  · rw [h]
  · rw [coeff_single_of_ne h, mul_zero, mul_zero]

variable (T U : k⸨X⸩) (hT : 0 < T.order) (hU : 0 < U.order)

private def remainder : k⸨X⸩ →+ k⸨X⸩ where
  toFun x := embed U hU x - embed T hT x - (U-T) * embed T hT (LaurentSeries.derivative k x)
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; ring

include hT in
private theorem diff_eq : U - T = T * (U/T-1) := by
  rw [mul_sub, mul_div_cancel₀ _ (parameter_ne_zero T hT), mul_one]

private theorem remainder_single (j : ℤ) (c : k) :
    remainder T U hT hU (single j c) =
      embed T hT (single j c) * ((U/T)^j-1-(j:k⸨X⸩)*(U/T-1)) := by
  have hpow : embed U hU (single j c) = embed T hT (single j c) * (U/T)^j := by
    rw [embed_single, embed_single, div_zpow, mul_assoc,
      mul_div_cancel₀ _ (zpow_ne_zero _ (parameter_ne_zero T hT))]
  have hder := congrArg (embed T hT) (euler_single j c)
  rw [map_mul, embed_X, map_mul, map_intCast] at hder
  change embed U hU (single j c) - _ - (U-T)*_ = _
  rw [hpow, diff_eq T U hT, mul_right_comm T, hder]
  ring

variable (a : ℤ) (ha : 0 < a) (hc : (a : WithTop ℤ) ≤ (U/T-1).orderTop)

include ha hc in
theorem ratio_orderTop : (U/T).orderTop = 0 :=
  ((orderTop_self_sub_one_pos_iff _).mp
    ((show (0 : WithTop ℤ) < a by exact_mod_cast ha).trans_le hc)).1

include hT hU ha hc in
theorem order_congr : U.order = T.order := by
  have hne := parameter_ne_zero T hT
  have hr := div_ne_zero (parameter_ne_zero U hU) hne
  have ho := ratio_orderTop T U a ha hc
  rw [← order_eq_orderTop_of_ne_zero hr, ← WithTop.coe_zero, WithTop.coe_eq_coe] at ho
  have h := order_mul hne hr
  rw [mul_div_cancel₀ _ hne, ho, add_zero] at h
  exact h

include hT hc in
private theorem linear_bound (x : k⸨X⸩) (r : ℤ) (hx : AtLeast r x) :
    AtLeast (T.order*r + a) ((U-T) * embed T hT (LaurentSeries.derivative k x)) := by
  rw [diff_eq T U hT, show T.order*r+a = T.order+a + T.order*(r-1) by ring]
  exact ((AtLeast.of_order T).mul (show AtLeast a (U/T-1) from hc)).mul
    (hx.derivative.substitute T hT)

include ha hc in
private theorem monomial_bound (j : ℤ) (c : k) :
    AtLeast (T.order*j + 2*a) (remainder T U hT hU (single j c)) := by
  rw [remainder_single, two_mul]
  have hr := div_ne_zero (parameter_ne_zero U hU) (parameter_ne_zero T hT)
  exact ((show AtLeast j (single j c) from orderTop_single_le).substitute T hT).mul
    (zpow_taylor (U/T) hr a (ratio_orderTop T U a ha hc) hc j).2

include ha hc in
private theorem tail_bound (x : k⸨X⸩) (r : ℤ) (hx : AtLeast r x) :
    AtLeast (T.order*r) (remainder T U hT hU x) := by
  have hu := hx.substitute U hU
  rw [order_congr T U hT hU a ha hc] at hu
  exact (hu.sub (hx.substitute T hT)).sub
    ((linear_bound T U hT a hc x r hx).weaken (by omega))

include ha hc in
/-- The Taylor remainder for every Laurent series gains twice the
relative order of proximity of the two parameters. -/
theorem embed_taylor (x : k⸨X⸩) :
    (↑(T.order * x.order + 2*a) : WithTop ℤ) ≤
      (embed U hU x - embed T hT x - (U-T) * embed T hT (LaurentSeries.derivative k x)).orderTop := by
  let r := x.order + 2*a
  let f := remainder T U hT hU
  change AtLeast _ (f x)
  rw [show f x = f (truncLT r x) + f (x - truncLT r x) by rw [← map_add, add_sub_cancel]]
  apply AtLeast.add
  · rw [trunc_sum, map_sum]
    apply AtLeast.sum
    intro j hj
    exact (monomial_bound T U hT hU a ha hc j (x.coeff j)).weaken
      (add_le_add_left (mul_le_mul_of_nonneg_left (Finset.mem_Ico.mp hj).1 hT.le) _)
  have tail : AtLeast r (x - truncLT r x) := by
    apply AtLeast.of_coeff
    intro i hi
    rw [coeff_sub, HahnSeries.coeff_truncLT, if_pos hi, sub_self]
  apply (tail_bound T U hT hU a ha hc _ r tail).weaken
  dsimp only [r]
  rw [mul_add]
  have h : 1 ≤ T.order := by omega
  nlinarith

include ha hc in
/-- Changing the parameter raises the order of the difference by at
least the relative order of proximity. -/
theorem embed_close (x : k⸨X⸩) :
    (↑(T.order * x.order + a) : WithTop ℤ) ≤ (embed U hU x - embed T hT x).orderTop := by
  have h : AtLeast (T.order * x.order + 2*a)
      (embed U hU x - embed T hT x - (U-T) * embed T hT (LaurentSeries.derivative k x)) :=
    embed_taylor T U hT hU a ha hc x
  have h' := (h.weaken (s := T.order * x.order + a) (by omega)).add
    (linear_bound T U hT a hc x x.order (AtLeast.of_order x))
  rwa [sub_add_cancel] at h'

end
end GL3LLC.LaurentEmbedding
