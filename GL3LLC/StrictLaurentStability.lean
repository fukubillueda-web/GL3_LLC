import GL3LLC.CorrectionCharacter

/-!
# Laurent precision in the stability of the correction character

In the numerator of the coefficient defining the correction character,
squaring preserves the precision of the unit jet. In the denominator,
cubing triples the relative precision in characteristic three. After
negative truncation these bounds still suffice for the logarithmic
residue at the prescribed unit depth in `lem:strict-kappa-stability`.
-/

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.StrictLaurentStability

open CorrectionCharacter FormalResidue LaurentSupport

variable {k : Type*} [Field k]

/-- Describe a strict bound on the support in terms of the ordinary
integer order, allowing the zero series separately. -/
theorem zero_or_order_gt_iff (x : k⸨X⸩) (n : ℤ) :
    x = 0 ∨ n < x.order ↔ ∀ i ≤ n, x.coeff i = 0 := by
  constructor
  · rintro (rfl | h) i hi
    · rfl
    · exact coeff_eq_zero_of_lt_order (hi.trans_lt h)
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    exact Or.inr (lt_of_not_ge fun he => hx (coeff_order_eq_zero.mp (h _ he)))

private theorem above_add {x y : k⸨X⸩} {n : ℤ}
    (hx : x = 0 ∨ n < x.order) (hy : y = 0 ∨ n < y.order) :
    x + y = 0 ∨ n < (x + y).order := by
  rw [zero_or_order_gt_iff] at hx hy ⊢
  intro i hi
  rw [coeff_add, hx i hi, hy i hi, zero_add]

private theorem above_sub {x y : k⸨X⸩} {n : ℤ}
    (hx : x = 0 ∨ n < x.order) (hy : y = 0 ∨ n < y.order) :
    x - y = 0 ∨ n < (x - y).order := by
  rw [zero_or_order_gt_iff] at hx hy ⊢
  intro i hi
  rw [coeff_sub, hx i hi, hy i hi, sub_zero]

private theorem above_mul {x y : k⸨X⸩} {n r : ℤ}
    (hx : x = 0 ∨ n < x.order) (hy : y.order = r) :
    x * y = 0 ∨ n + r < (x * y).order := by
  by_cases h : x * y = 0
  · exact Or.inl h
  have hx0 := left_ne_zero_of_mul h
  have hy0 := right_ne_zero_of_mul h
  right
  rw [order_mul hx0 hy0, hy]
  exact add_lt_add_left (hx.resolve_left hx0) _

private theorem above_div {x y : k⸨X⸩} {n r : ℤ}
    (hx : x = 0 ∨ n < x.order) (hy : y ≠ 0) (hyr : y.order = r) :
    x / y = 0 ∨ n - r < (x / y).order := by
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  have he := order_mul (div_ne_zero hx0 hy) hy
  rw [div_mul_cancel₀ _ hy, hyr] at he
  right
  exact (sub_lt_iff_lt_add).mpr ((hx.resolve_left hx0).trans_eq he)

private theorem above_shift (c : k) (m : ℤ) {x : k⸨X⸩} {n : ℤ}
    (hx : x = 0 ∨ n < x.order) :
    single m c * x = 0 ∨ m + n < (single m c * x).order := by
  rw [zero_or_order_gt_iff] at hx ⊢
  intro i hi
  rw [coeff_single_mul, hx _ (by omega), mul_zero]

private theorem sq_close (W W' : k⸨X⸩) (n : ℤ) (hW : W.order = 0) (hW' : W'.order = 0)
    (hw : W - W' = 0 ∨ n < (W - W').order) :
    W ^ 2 - W' ^ 2 = 0 ∨ n < (W ^ 2 - W' ^ 2).order := by
  have he := above_add (above_mul hw hW) (above_mul hw hW')
  rwa [show (W - W') * W + (W - W') * W' = W ^ 2 - W' ^ 2 by ring, add_zero] at he

private theorem cube_close [CharP k 3] (D D' : k⸨X⸩) (n w : ℤ)
    (h : D - D' = 0 ∨ n < 3 * ((D - D').order - w)) :
    D ^ 3 - D' ^ 3 = 0 ∨ n + 3 * w < (D ^ 3 - D' ^ 3).order := by
  have h3 : (3 : k⸨X⸩) = 0 := by
    rw [← map_ofNat (HahnSeries.C : k →+* k⸨X⸩) 3, ← Nat.cast_three,
      CharP.cast_eq_zero k 3, map_zero]
  have he : D ^ 3 - D' ^ 3 = (D - D') ^ 3 := by
    linear_combination (D ^ 2 * D' - D * D' ^ 2) * h3
  rw [he]
  rcases h with h | h
  · left
    simp [h]
  · right
    rw [order_pow, nsmul_eq_mul]
    omega

/-- The full Laurent coefficient is stable through degree `-j`. The
two denominator errors occur as a difference of cubes, so only a
third as much relative precision is needed on the derivative jets. -/
theorem full_coefficient_close [CharP k 3] (m w j : ℤ) (a : k) (W W' D D' : k⸨X⸩)
    (hW : W.order = 0) (hW' : W'.order = 0)
    (hD : D ≠ 0) (hD' : D' ≠ 0) (hd : D.order = w) (hd' : D'.order = w)
    (hWW' : W - W' = 0 ∨ 3 * w - m - j < (W - W').order)
    (hDD' : D - D' = 0 ∨ 3 * w - m - j < 3 * ((D - D').order - w)) :
    let R := actualCorrectionCoefficient m a W D
    let R' := actualCorrectionCoefficient m a W' D'
    R - R' = 0 ∨ -j < (R - R').order := by
  let n := 3 * w - m - j
  have h₁ : (D ^ 3).order = 3 * w := by rw [order_pow, hd, nsmul_eq_mul]; norm_num
  have h₂ : (D' ^ 3).order = 3 * w := by rw [order_pow, hd', nsmul_eq_mul]; norm_num
  have h₃ : (W' ^ 2).order = 0 := by rw [order_pow, hW', smul_zero]
  have hnum := above_mul (sq_close W W' n hW hW' hWW') h₂
  have hden := above_mul (cube_close D D' n w hDD') h₃
  rw [add_zero] at hden
  have hdiff := above_sub hnum hden
  have hdiv := above_div (above_div hdiff (pow_ne_zero 3 hD) h₁)
    (pow_ne_zero 3 hD') h₂
  have h := above_shift ((m : k) * a⁻¹) m hdiv
  have he : single m ((m : k) * a⁻¹) *
      (((W ^ 2 - W' ^ 2) * D' ^ 3 - (D ^ 3 - D' ^ 3) * W' ^ 2) / D ^ 3 / D' ^ 3) =
      actualCorrectionCoefficient m a W D - actualCorrectionCoefficient m a W' D' := by
    unfold actualCorrectionCoefficient
    field_simp
    ring
  rw [he, show m + (n + 3 * w - 3 * w - 3 * w) = -j by unfold n; omega] at h
  exact h

/-- Negative truncation preserves the coefficient bound, including when
the two negative parts are equal. -/
theorem coefficient_close [CharP k 3] (m w j : ℤ) (a : k) (W W' D D' : k⸨X⸩)
    (hW : W.order = 0) (hW' : W'.order = 0)
    (hD : D ≠ 0) (hD' : D' ≠ 0) (hd : D.order = w) (hd' : D'.order = w)
    (hWW' : W - W' = 0 ∨ 3 * w - m - j < (W - W').order)
    (hDD' : D - D' = 0 ∨ 3 * w - m - j < 3 * ((D - D').order - w)) :
    let H := actualNegativeCorrectionCoefficient m a W D
    let H' := actualNegativeCorrectionCoefficient m a W' D'
    H - H' = 0 ∨ -j < (H - H').order := by
  have h := full_coefficient_close m w j a W W' D D' hW hW' hD hD' hd hd' hWW' hDD'
  dsimp only [actualNegativeCorrectionCoefficient] at h ⊢
  rw [zero_or_order_gt_iff] at h ⊢
  intro i hi
  rw [coeff_sub, HahnSeries.coeff_truncLT, HahnSeries.coeff_truncLT]
  split
  · simpa only [coeff_sub] using h i hi
  · exact sub_zero _

/-- Only the coefficients through degree `-j` can pair with a principal
unit of depth at least `j`. -/
theorem correctionValue_eq (Ψ : AddChar k ℂˣ) (j : ℤ) (hj : 0 < j) (H H' f : k⸨X⸩)
    (hH : H - H' = 0 ∨ -j < (H - H').order) (hf : f = 1 ∨ j ≤ (f - 1).order) :
    correctionValue Ψ H f = correctionValue Ψ H' f := by
  rcases hf with rfl | hf
  · rw [correctionValue_one, correctionValue_one]
  have hlog := logDerivative_one_add_zero_or_order_gt (f - 1) (j - 1)
    (by omega) (by omega)
  rw [add_sub_cancel] at hlog
  have hz : ((H - H') * logDerivative f).coeff 0 = 0 := by
    rcases hlog with hlog | hlog
    · rw [hlog, mul_zero]
      rfl
    have hm := above_mul (y := logDerivative f) hH rfl
    exact (zero_or_order_gt_iff _ _).mp hm 0 (by omega)
  rw [sub_mul, coeff_sub, sub_eq_zero] at hz
  exact congrArg Ψ (congrArg Neg.neg hz)

/-- Stability of the correction character under a simultaneous change of
the two defining Laurent series. -/
theorem correctionValue_stable [CharP k 3] (Ψ : AddChar k ℂˣ)
    (m w j : ℤ) (hj : 0 < j) (a : k) (W W' D D' : k⸨X⸩)
    (hW : W.order = 0) (hW' : W'.order = 0)
    (hD : D ≠ 0) (hD' : D' ≠ 0) (hd : D.order = w) (hd' : D'.order = w)
    (hWW' : W - W' = 0 ∨ 3 * w - m - j < (W - W').order)
    (hDD' : D - D' = 0 ∨ 3 * w - m - j < 3 * ((D - D').order - w))
    (f : k⸨X⸩) (hf : f = 1 ∨ j ≤ (f - 1).order) :
    correctionValue Ψ (actualNegativeCorrectionCoefficient m a W D) f =
      correctionValue Ψ (actualNegativeCorrectionCoefficient m a W' D') f :=
  correctionValue_eq Ψ j hj _ _ f
    (coefficient_close m w j a W W' D D' hW hW' hD hD' hd hd' hWW' hDD') hf

end GL3LLC.StrictLaurentStability
