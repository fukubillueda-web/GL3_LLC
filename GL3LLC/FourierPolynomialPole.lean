import GL3LLC.WittCritical

/-!
# Pole orders of polynomial phases at infinity

Evaluating a polynomial in the inverse parameter identifies its degree
with its pole order. For pole order prime to three the Artin–Schreier
character has precisely this Swan conductor.
-/

open LanglandsFirstMainLemma Polynomial
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier.Component

variable {K : Type} [Field K]

/-- Laurent expansion of a polynomial at the point at infinity. -/
noncomputable def infinityPhase (p : Polynomial K) : K⸨X⸩ :=
  p.eval₂ HahnSeries.C (HahnSeries.single (-1 : ℤ) 1)

theorem infinityPhase_coeff (p : Polynomial K) (n : ℕ) :
    (infinityPhase p).coeff (-(n : ℤ)) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [infinityPhase, eval₂_add, HahnSeries.coeff_add, coeff_add] at *
    rw [hp,hq]
  | monomial i a =>
    simp [infinityPhase, HahnSeries.C_apply, HahnSeries.single_pow, HahnSeries.single_mul_single,
      HahnSeries.coeff_single, coeff_monomial, eq_comm]

theorem infinityPhase_ne_zero (p : Polynomial K) (hp : p ≠ 0) :
    infinityPhase p ≠ 0 := by
  intro h
  apply leadingCoeff_ne_zero.mpr hp
  rw [leadingCoeff, ← infinityPhase_coeff, h, HahnSeries.coeff_zero]

theorem infinityPhase_order (p : Polynomial K) (hp : 0 < p.natDegree) :
    (infinityPhase p).order = -(p.natDegree : ℤ) := by
  have h := ne_zero_of_natDegree_gt hp
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (le_of_not_gt ?_)
  · rw [infinityPhase_coeff]
    exact leadingCoeff_ne_zero.mpr h
  intro hlt
  apply infinityPhase_ne_zero p h
  apply HahnSeries.coeff_order_eq_zero.mp
  let i := (-(infinityPhase p).order).toNat
  have hi : (infinityPhase p).order = -(i : ℤ) := by dsimp [i]; omega
  rw [hi, infinityPhase_coeff]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem infinityPhase_ord [Finite K] (p : Polynomial K) (hp : 0 < p.natDegree) :
    ord K⸨X⸩ (infinityPhase p) = ↑(-(p.natDegree : ℤ)) := by
  rw [WittPolar.ord_laurent (infinityPhase_ne_zero p (ne_zero_of_natDegree_gt hp)),
    infinityPhase_order p hp]

theorem infinityPhase_conductor [Finite K] [CharP K 3] (p : Polynomial K)
    (hp : 0 < p.natDegree) (h3 : ¬ 3 ∣ p.natDegree) :
    IsMultiplicativeConductor K⸨X⸩ (asChar K (infinityPhase p)) (p.natDegree + 1) :=
  asChar_conductor K _ _ hp h3 (infinityPhase_ord p hp)

theorem infinityPhase_conductor_eq [Finite K] [CharP K 3] (p : Polynomial K)
    (hp : 0 < p.natDegree) (h3 : ¬ 3 ∣ p.natDegree) :
    (canonicalLocalQuasiCharData K⸨X⸩ (asChar K (infinityPhase p))).conductor = p.natDegree + 1 :=
  asChar_conductor_eq K _ _ hp h3 (infinityPhase_ord p hp)

theorem natDegree_quartic (t : K) :
    (X^4 + C t * X^2).natDegree = 4 := by
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  exact (natDegree_C_mul_le t _).trans_lt (by simp)

theorem natDegree_quadratic (α β γ : K) (hα : α ≠ 0) :
    (C α * X^2 + C β * X + C γ).natDegree = 2 := by
  have h : (C α * X^2 + C β * X).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ hα]
    exact (natDegree_C_mul_le β _).trans_lt (by rw [natDegree_C_mul_X_pow _ _ hα]; simp)
  rw [natDegree_add_eq_left_of_natDegree_lt, h]
  simp [h]

variable [Finite K] [CharP K 3]

theorem quartic_conductor (t : K) :
    (canonicalLocalQuasiCharData K⸨X⸩
      (asChar K (infinityPhase (X^4 + C t * X^2)))).conductor = 5 := by
  rw [infinityPhase_conductor_eq] <;> rw [natDegree_quartic] <;> decide

theorem quadratic_conductor (α β γ : K) (hα : α ≠ 0) :
    (canonicalLocalQuasiCharData K⸨X⸩
      (asChar K (infinityPhase (C α * X^2 + C β * X + C γ)))).conductor = 3 := by
  rw [infinityPhase_conductor_eq] <;> rw [natDegree_quadratic _ _ _ hα] <;> decide

end GL3LLC.Fourier.Component
