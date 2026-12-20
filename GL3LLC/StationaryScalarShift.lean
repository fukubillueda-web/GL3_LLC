import LanglandsFirstMainLemma.Basic.CharacterConductors
import Mathlib.Tactic

/-!
# The stationary scalar shift for the actual characters

The quadratic restriction is applied to the actual unit `alpha/x`.
The remaining cubic scalar is killed by its valuation depth, giving the
negative quadratic correction in the stationary local-constant formula.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryScalarShift

/-- The exact scalar identity before discarding the cubic remainder. -/
theorem scalar_shift_phase_identity
    {F : Type*} [Field F] (x q : F) (hx : x ≠ 0) (h2 : (2 : F) ≠ 0) :
    q - (x + q) * (q / x - (q / x) ^ 2 / 2) =
      -(q ^ 2 / (2 * x)) + q ^ 3 / (2 * x ^ 2) := by
  field_simp [hx, h2]
  ring

/-- Scalar shifting with the single quadratic evaluation displayed. -/
theorem scalar_shift_of_quadratic_value
    (F : Type*) [Field F] [TopologicalSpace F]
    (theta : ContinuousQuasiChar F) (psi : ContinuousAddChar F)
    (x alpha : Fˣ) (q : F) (halpha : (alpha : F) = (x : F) + q)
    (h2 : (2 : F) ≠ 0)
    (hquad : theta (alpha / x) =
      psi ((alpha : F) * (q / (x : F) - (q / (x : F)) ^ 2 / 2)))
    (hcubic : psi (q ^ 3 / (2 * (x : F) ^ 2)) = 1) :
    (theta alpha)⁻¹ * psi (alpha : F) =
      (theta x)⁻¹ * psi (x : F) * psi (-(q ^ 2 / (2 * (x : F)))) := by
  let t : F := (alpha : F) * (q / (x : F) - (q / (x : F)) ^ 2 / 2)
  have hphase : q - t =
      -(q ^ 2 / (2 * (x : F))) + q ^ 3 / (2 * (x : F) ^ 2) := by
    dsimp [t]
    rw [halpha]
    exact scalar_shift_phase_identity (x : F) q x.ne_zero h2
  have harg : q = t + -(q ^ 2 / (2 * (x : F))) +
      q ^ 3 / (2 * (x : F) ^ 2) := by linear_combination hphase
  have hpsiQ := congrArg psi harg
  simp only [ContinuousAddChar.map_add_eq_mul, hcubic, mul_one] at hpsiQ
  have htheta : theta alpha = theta x * psi t := by
    have hmul : x * (alpha / x) = alpha := by
      simp [div_eq_mul_inv]
    rw [← hmul, map_mul, hquad]
  have hpsiAlpha : psi (alpha : F) = psi (x : F) * psi q := by
    rw [halpha, ContinuousAddChar.map_add_eq_mul]
  rw [htheta, hpsiAlpha, hpsiQ]
  simp only [mul_inv_rev]
  calc
    _ = ((psi t)⁻¹ * psi t) *
        ((theta x)⁻¹ * psi (x : F) * psi (-(q ^ 2 / (2 * (x : F))))) := by
      ac_rfl
    _ = _ := by rw [inv_mul_cancel, one_mul]

section LocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The prescribed scalar displacement puts the actual ratio into the
positive unit layer on which the quadratic formula is known. -/
theorem scalar_ratio_mem_unitFiltration
    (j : ℕ) (hj : 0 < j) (x alpha : Fˣ) (q : F)
    (halpha : (alpha : F) = (x : F) + q)
    (hqx : q / (x : F) ∈ lattice F (j : ℤ)) :
    alpha / x ∈ unitFiltration F j := by
  have hval : ((alpha / x : Fˣ) : F) - 1 = q / (x : F) := by
    rw [Units.val_div_eq_div_val, halpha]
    field_simp [x.ne_zero]
    ring
  cases j with
  | zero => omega
  | succ j =>
      apply (mem_unitFiltration_succ_iff_sub_mem_lattice F j (alpha / x)).2
      rwa [hval]

/-- Apply the full quadratic restriction at `alpha/x`, without assuming a
separate value for that unit. -/
theorem scalar_shift_of_quadratic_restriction
    (theta : ContinuousQuasiChar F) (psi : ContinuousAddChar F)
    (j : ℕ) (hj : 0 < j) (x alpha : Fˣ) (q : F)
    (halpha : (alpha : F) = (x : F) + q) (h2 : (2 : F) ≠ 0)
    (hquad : ∀ u : Fˣ, u ∈ unitFiltration F j →
      theta u = psi ((alpha : F) * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (hqx : q / (x : F) ∈ lattice F (j : ℤ))
    (hcubic : psi (q ^ 3 / (2 * (x : F) ^ 2)) = 1) :
    (theta alpha)⁻¹ * psi (alpha : F) =
      (theta x)⁻¹ * psi (x : F) * psi (-(q ^ 2 / (2 * (x : F)))) := by
  have hu := scalar_ratio_mem_unitFiltration F j hj x alpha q halpha hqx
  have hvalue := hquad (alpha / x) hu
  have hval : ((alpha / x : Fˣ) : F) - 1 = q / (x : F) := by
    rw [Units.val_div_eq_div_val, halpha]
    field_simp [x.ne_zero]
    ring
  rw [hval] at hvalue
  exact scalar_shift_of_quadratic_value F theta psi x alpha q halpha h2 hvalue hcubic

/-- The manuscript's numerical inequality puts the cubic remainder in the
additive conductor lattice. This uses the actual field valuation. -/
theorem cubic_remainder_mem_lattice
    (w d S : ℕ) (x q : F)
    (h2 : ord F (2 : F) = 0) (hx : ord F x = ((-(S : ℤ)) : WithTop ℤ))
    (hq : q ∈ lattice F (-(w : ℤ) - (d : ℤ)))
    (hdepth : (1 : ℤ) ≤ 2 * (S : ℤ) - 2 * (w : ℤ) - 3 * (d : ℤ)) :
    q ^ 3 / (2 * x ^ 2) ∈ lattice F (1 - (w : ℤ)) := by
  have hq3 : q ^ 3 ∈ lattice F (-3 * ((w : ℤ) + (d : ℤ))) := by
    have h := mul_mem_lattice F (mul_mem_lattice F hq hq) hq
    have hd : (-(w : ℤ) - (d : ℤ)) + (-(w : ℤ) - (d : ℤ)) +
        (-(w : ℤ) - (d : ℤ)) = -3 * ((w : ℤ) + (d : ℤ)) := by omega
    simpa only [hd, pow_succ, pow_two, pow_zero, one_mul] using h
  have hinv : (2 * x ^ 2)⁻¹ ∈ lattice F (2 * (S : ℤ)) := by
    rw [mem_lattice, ord_inv, ord_mul, ord_pow, h2, hx]
    simp [two_nsmul, two_mul]
  have hmul := mul_mem_lattice F hq3 hinv
  have hdeep := lattice_antitone F
    (show 1 - (w : ℤ) ≤ -3 * ((w : ℤ) + (d : ℤ)) + 2 * (S : ℤ) by omega) hmul
  simpa only [div_eq_mul_inv] using hdeep

theorem cubic_remainder_character_eq_one
    (psi : LocalAddCharData F) (w d S : ℕ)
    (hcond : psi.conductor = (w : ℤ) - 1) (x q : F)
    (h2 : ord F (2 : F) = 0) (hx : ord F x = ((-(S : ℤ)) : WithTop ℤ))
    (hq : q ∈ lattice F (-(w : ℤ) - (d : ℤ)))
    (hdepth : (1 : ℤ) ≤ 2 * (S : ℤ) - 2 * (w : ℤ) - 3 * (d : ℤ)) :
    psi.character (q ^ 3 / (2 * x ^ 2)) = 1 := by
  apply psi.isConductor.trivial
  simpa only [hcond, neg_sub] using
    cubic_remainder_mem_lattice F w d S x q h2 hx hq hdepth

/-- The actual scalar-shift formula from the full quadratic restriction and
the manuscript valuation bounds; no single-unit or cubic-value certificate
is assumed. -/
theorem scalar_shift_of_depth
    (theta : ContinuousQuasiChar F) (psi : LocalAddCharData F)
    (w d S j : ℕ) (hj : 0 < j) (hcond : psi.conductor = (w : ℤ) - 1)
    (x alpha : Fˣ) (q : F) (halpha : (alpha : F) = (x : F) + q)
    (h2 : ord F (2 : F) = 0)
    (hx : ord F (x : F) = ((-(S : ℤ)) : WithTop ℤ))
    (hq : q ∈ lattice F (-(w : ℤ) - (d : ℤ)))
    (hdepth : (1 : ℤ) ≤ 2 * (S : ℤ) - 2 * (w : ℤ) - 3 * (d : ℤ))
    (hqx : q / (x : F) ∈ lattice F (j : ℤ))
    (hquad : ∀ u : Fˣ, u ∈ unitFiltration F j →
      theta u = psi.character
        ((alpha : F) * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) :
    (theta alpha)⁻¹ * psi.character (alpha : F) =
      (theta x)⁻¹ * psi.character (x : F) *
        psi.character (-(q ^ 2 / (2 * (x : F)))) := by
  have h2ne : (2 : F) ≠ 0 := (ord_ne_top_iff F).1 (by rw [h2]; simp)
  exact scalar_shift_of_quadratic_restriction F theta psi.character j hj
    x alpha q halpha h2ne hquad hqx
    (cubic_remainder_character_eq_one F psi w d S hcond (x : F) q h2 hx hq hdepth)

/-- Complex-valued form for composition with the finite local constant. -/
theorem scalar_shift_of_depth_complex
    (theta : ContinuousQuasiChar F) (psi : LocalAddCharData F)
    (w d S j : ℕ) (hj : 0 < j) (hcond : psi.conductor = (w : ℤ) - 1)
    (x alpha : Fˣ) (q : F) (halpha : (alpha : F) = (x : F) + q)
    (h2 : ord F (2 : F) = 0)
    (hx : ord F (x : F) = ((-(S : ℤ)) : WithTop ℤ))
    (hq : q ∈ lattice F (-(w : ℤ) - (d : ℤ)))
    (hdepth : (1 : ℤ) ≤ 2 * (S : ℤ) - 2 * (w : ℤ) - 3 * (d : ℤ))
    (hqx : q / (x : F) ∈ lattice F (j : ℤ))
    (hquad : ∀ u : Fˣ, u ∈ unitFiltration F j →
      theta u = psi.character
        ((alpha : F) * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) :
    (theta alpha : ℂ)⁻¹ * (psi.character (alpha : F) : ℂ) =
      (theta x : ℂ)⁻¹ * (psi.character (x : F) : ℂ) *
        (psi.character (-(q ^ 2 / (2 * (x : F)))) : ℂ) := by
  simpa only [Units.val_mul, Units.val_inv_eq_inv_val] using
    congrArg (fun z : ℂˣ => (z : ℂ))
    (scalar_shift_of_depth F theta psi w d S j hj hcond x alpha q halpha h2 hx
      hq hdepth hqx hquad)

end LocalField
end GL3LLC.StationaryScalarShift
