import GL3LLC.WittCritical

/-!
# The Legendre conditions for cubic deformation

At a separable fibre the derivative of the base parameter has order three.
The critical monomial and the residual Witt differential then determine both
logarithmic derivatives and the quadratic factor in the Fourier transform.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open WittPolar HahnSeries

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3] {n : ℕ}

local notation "u" => (single (1 : ℤ) (1 : k))
local notation "δ" => LaurentSeries.derivative (V := k) k

private theorem ord_m (m : ℕ) (hp : ¬ 3 ∣ m) :
    ord k⸨X⸩ (m : k⸨X⸩) = 0 := by
  have hm : (m : k) ≠ 0 := (CharP.cast_eq_zero_iff k 3 m).not.mpr hp
  rw [← single_zero_natCast, ord_laurent (single_ne_zero hm), order_single hm]
  rfl

omit [Finite k] [CharP k 3] in
private theorem derivative_inv (T : k⸨X⸩) : δ (T⁻¹) = -(T⁻¹ ^ 2) * δ T :=
  (derivation k).leibniz_inv T

omit [Finite k] [CharP k 3] in
/-- The differential formula for the residual vector yields the critical equation. -/
theorem legendre_equation (A : WittPolar.Vector k n) (m : ℕ) (c : kˣ) (T B : k⸨X⸩)
    (hprod : B * T = criticalB m c)
    (hD : D (A + last n B) = -B * δ T / T) :
    D A + T⁻¹ * δ (criticalB m c) = 0 := by
  have ht : T ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ criticalB_ne_zero m c)
  rw [D_add_last, eq_div_iff ht] at hD
  rw [← hprod, LaurentSupport.derivative_mul]
  field_simp
  linear_combination hD

omit [Finite k] in
/-- In characteristic three the Euler derivative of the monomial is
`-m` times the monomial. Hence the critical equation recovers `m B`. -/
theorem legendre_euler (A : WittPolar.Vector k n) (m : ℕ) (c : kˣ) (T B : k⸨X⸩)
    (hprod : B * T = criticalB m c)
    (hD : D (A + last n B) = -B * δ T / T) :
    u * D A = (m : k⸨X⸩) * B := by
  have ht : T ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ criticalB_ne_zero m c)
  have he : u * δ (criticalB m c) = -(m : k⸨X⸩) * criticalB m c := euler_criticalB m c
  have h := legendre_equation A m c T B hprod hD
  rw [eq_neg_of_add_eq_zero_left h, mul_neg, mul_left_comm, he, ← hprod]
  field_simp

theorem legendre_b_log (m : ℕ) (c : kˣ) (hp : ¬ 3 ∣ m) :
    ord k⸨X⸩ (u * δ (criticalB m c) / criticalB m c) = 0 ∧
    δ (criticalB m c) ≠ 0 := by
  have he : u * δ (criticalB m c) = -(m : k⸨X⸩) * criticalB m c := euler_criticalB m c
  have hm : (m : k⸨X⸩) ≠ 0 := (CharP.cast_eq_zero_iff k⸨X⸩ 3 m).not.mpr hp
  constructor
  · rw [he, mul_div_cancel_right₀ _ (criticalB_ne_zero m c), ord_neg, ord_m m hp]
  · apply right_ne_zero_of_mul (a := u)
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr hm) (criticalB_ne_zero m c)

omit [CharP k 3] in
theorem legendre_d_log (T : k⸨X⸩) (hT : ord k⸨X⸩ T = 3) (hdT : ord k⸨X⸩ (δ T) = 3) :
    ord k⸨X⸩ (u * δ (T⁻¹) / T⁻¹) = 1 ∧ δ (T⁻¹) ≠ 0 := by
  have ht : T ≠ 0 := (ord_ne_top_iff _).mp (by rw [hT]; simp)
  have hd : δ T ≠ 0 := (ord_ne_top_iff _).mp (by rw [hdT]; simp)
  rw [derivative_inv]
  constructor
  · rw [show u * (-(T⁻¹ ^ 2) * δ T) / T⁻¹ = -(u * δ T) / T by field_simp,
      ord_div, ord_neg, ord_mul, laurent_ord_monomial, hT, hdT]
    change (↑((1 + 3 : ℤ) - 3) : WithTop ℤ) = ↑(1 : ℤ)
    norm_num
  · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ht))) hd

/-- Differential and valuation conditions for the Legendre transform at the
separable fibres. No standardness assumption on the Witt vector is needed. -/
theorem legendre (A : WittPolar.Vector k n) (m : ℕ) (c : kˣ) (T B : k⸨X⸩)
    (hp : ¬ 3 ∣ m) (hT : ord k⸨X⸩ T = 3) (hdT : ord k⸨X⸩ (δ T) = 3)
    (hB : ord k⸨X⸩ B = ↑(-(m : ℤ))) (hprod : B * T = criticalB m c)
    (hD : D (A + last n B) = -B * δ T / T) :
    A ≠ 0 ∧ ord k⸨X⸩ (u * D A) = ↑(-(m : ℤ)) ∧
    D A + T⁻¹ * δ (criticalB m c) = 0 ∧
    ord k⸨X⸩ (u * δ (criticalB m c) / criticalB m c) = 0 ∧
    ord k⸨X⸩ (u * δ (T⁻¹) / T⁻¹) = 1 ∧
    δ (criticalB m c) ≠ 0 ∧ δ (T⁻¹) ≠ 0 := by
  obtain ⟨hb, hdb⟩ := legendre_b_log m c hp
  obtain ⟨hd, hdd⟩ := legendre_d_log T hT hdT
  have ho : ord k⸨X⸩ (u * D A) = ↑(-(m : ℤ)) := by
    rw [legendre_euler A m c T B hprod hD, ord_mul, ord_m m hp, zero_add, hB]
  refine ⟨?_, ho, legendre_equation A m c T B hprod hD, hb, hd, hdb, hdd⟩
  intro h
  rw [h, D_zero, mul_zero, ord_zero] at ho
  exact WithTop.coe_ne_top ho.symm

/-- Cancellation of the Kummer and square-completion factors. The second
equality exhibits the square by which the two representatives differ. -/
theorem legendre_square (m : ℕ) (c : kˣ) (T B : k⸨X⸩)
    (hp : ¬ 3 ∣ m) (hT : ord k⸨X⸩ T = 3) (hprod : B * T = criticalB m c) :
    (-(m : k⸨X⸩) * B) * (-1 / 2 * (δ (T⁻¹) / δ (criticalB m c))) =
      u * δ T / (2 * T ^ 3) ∧
    u * δ T / (2 * T ^ 3) = (u * δ T / (2 * T)) * (T⁻¹) ^ 2 := by
  have ht : T ≠ 0 := (ord_ne_top_iff _).mp (by rw [hT]; simp)
  have hb := (legendre_b_log m c hp).2
  have he : -(m : k⸨X⸩) * B = u * δ (criticalB m c) / T := by
    have h : u * δ (criticalB m c) = -(m : k⸨X⸩) * criticalB m c := euler_criticalB m c
    rw [eq_div_iff ht, h, mul_assoc, hprod]
  constructor
  · rw [he, derivative_inv]
    field_simp
  · field_simp

theorem legendre_square_order (T : k⸨X⸩)
    (hT : ord k⸨X⸩ T = 3) (hdT : ord k⸨X⸩ (δ T) = 3) :
    ord k⸨X⸩ (u * δ T / (2 * T)) = 1 := by
  have h2 : ord k⸨X⸩ (2 : k⸨X⸩) = 0 := by
    simpa using ord_m (k := k) 2 (by decide)
  rw [ord_div, ord_mul, ord_mul, laurent_ord_monomial, h2, zero_add, hT, hdT]
  change (↑((1 + 3 : ℤ) - 3) : WithTop ℤ) = ↑(1 : ℤ)
  norm_num

end

end GL3LLC.Fourier
