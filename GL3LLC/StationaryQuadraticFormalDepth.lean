import GL3LLC.FormalResidue
import GL3LLC.CubicStationaryArithmetic
import Mathlib.Tactic

open scoped LaurentSeries
open HahnSeries

namespace GL3LLC.StationaryQuadraticFormalDepth

/-! The quadratic-phase depth and its integral scaling exponent both follow
from the stationary denominator gap.  The zero numerator is included. -/

theorem negative_quadratic_order_lower_bound
    {k : Type*} [Field k] [CharP k 3]
    (w d R S : ℕ) (Q P : k⸨X⸩)
    (hP0 : P ≠ 0) (hPord : P.order = -(S : ℤ))
    (hQord : -((w + d : ℕ) : ℤ) ≤ Q.order)
    (hgap : w + 2 * d ≤ R + S) :
    -((w + R : ℕ) : ℤ) ≤
      (-(Q ^ 2 / ((2 : k⸨X⸩) * P))).order := by
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  letI : CharP (k⸨X⸩) 3 :=
    CharP.of_ringHom_of_ne_zero (HahnSeries.C : k →+* k⸨X⸩)
      3 (by norm_num)
  have h20 : (2 : k⸨X⸩) ≠ 0 := by
    intro h
    have hdvd : (3 : ℕ) ∣ 2 :=
      (CharP.cast_eq_zero_iff (k⸨X⸩) 3 2).mp h
    norm_num at hdvd
  have h2ord : (2 : k⸨X⸩).order = 0 := by
    simpa only [map_ofNat] using
      (HahnSeries.order_C (R := k) (Γ := ℤ) (r := (2 : k)))
  have hden0 : (2 : k⸨X⸩) * P ≠ 0 := mul_ne_zero h20 hP0
  have hdenord : ((2 : k⸨X⸩) * P).order = -(S : ℤ) := by
    rw [HahnSeries.order_mul h20 hP0, h2ord, hPord, zero_add]
  have hquot := HahnSeries.order_mul
    (div_ne_zero (pow_ne_zero 2 hQ0) hden0) hden0
  rw [div_mul_cancel₀ _ hden0, HahnSeries.order_pow, hdenord] at hquot
  rw [HahnSeries.order_neg]
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hquot
  omega

theorem negative_quadratic_phase_order_lower_bound
    {k : Type*} [Field k] [CharP k 3]
    (w d R S : ℕ) (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (a : k) (ha : a ≠ 0) (C Q : k⸨X⸩)
    (hphaseord : (GL3LLC.FormalResidue.phase m a C).order = -(S : ℤ))
    (hQord : -((w + d : ℕ) : ℤ) ≤ Q.order)
    (hgap : w + 2 * d ≤ R + S) :
    -((w + R : ℕ) : ℤ) ≤
      (-(Q ^ 2 /
        ((2 : k⸨X⸩) * GL3LLC.FormalResidue.phase m a C))).order := by
  exact negative_quadratic_order_lower_bound w d R S Q
    (GL3LLC.FormalResidue.phase m a C)
    (GL3LLC.FormalResidue.phase_ne_zero m hm a ha C) hphaseord hQord hgap

theorem quadratic_scaling_shift_identity
    (w d R S : ℕ) (hgap : w + 2 * d ≤ R + S) :
    (w + R + S - 2 * (w + d)) + 2 * (w + d) = w + R + S := by
  exact Nat.sub_add_cancel (by omega)

theorem exists_quadratic_scaling_shift
    (w d R S : ℕ) (hgap : w + 2 * d ≤ R + S) :
    ∃ s : ℕ, s + 2 * (w + d) = w + R + S := by
  exact ⟨w + R + S - 2 * (w + d),
    quadratic_scaling_shift_identity w d R S hgap⟩

open GL3LLC.CubicStationaryArithmetic

theorem canonical_stationary_coordinate_bounds
    {m w d : ℕ} (hw : 0 < w) (hmw : 2 * w ≤ m)
    (hm3w : m < 3 * w) (hprime : ¬ 3 ∣ m)
    (hjlow : statDepth m w d ≤ d) :
    corrR m w < w ∧
      w + 2 * d ≤ corrR m w + S m d ∧
      statDepth m w d + w + d ≤ S m d ∧
      d - statDepth m w d ≤ corrR m w := by
  have hm : 0 < m := by omega
  obtain ⟨hdw, hdj, hR⟩ :=
    low_stationary_correction_range hm hw hmw hm3w hprime hjlow
  have hjk := low_stationary_implies_kstar hm hw hmw hprime hjlow
  have hmS : m ≤ S m d := Nat.le_max_left _ _
  have hjbound : statDepth m w d + w + d ≤ S m d := by
    unfold kstar at hjk
    omega
  refine ⟨by omega, ?_, hjbound, hdj⟩
  have hneq : m ≠ 3 * d := three_not_dvd_neq_three_mul hprime
  by_cases hmd : 3 * d ≤ m
  · have hS : S m d = m := Nat.max_eq_left hmd
    rw [hS]
    unfold corrR
    omega
  · have hS : S m d = 3 * d := Nat.max_eq_right (by omega)
    rw [hS]
    unfold corrR
    omega

theorem canonical_stationary_coordinate_precision
    {m w : ℕ} (hw : 0 < w) (hmw : 2 * w ≤ m)
    (hm3w : m < 3 * w) (hprime : ¬ 3 ∣ m)
    (e : ℤ) (hwE : (w : ℤ) ≤ 3 * e) :
    ((corrR m w + 1 : ℕ) : ℤ) ≤ e := by
  have hR := corrR_lt_ceil_third hw hmw hm3w hprime
  omega

end GL3LLC.StationaryQuadraticFormalDepth
