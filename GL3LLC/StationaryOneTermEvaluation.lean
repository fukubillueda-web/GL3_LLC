import GL3LLC.StationaryScalarShift
import GL3LLC.StationaryEvenLocalConstant
import GL3LLC.StationaryQuadraticConductor

/-!
# The actual one-term stationary evaluation at even conductor

The full quadratic restriction gives the half-depth linearization needed
by Lamprecht's formula. The numerical stationary bounds put the actual
ratio `q/x` in that quadratic restriction and kill its cubic error.
The conclusion evaluates `deltaFinite` for every admissible denominator.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.StationaryOneTermEvaluation

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The order of the denominator and the displacement lattice put the
actual ratio in the unit depth used by the quadratic restriction. -/
theorem ratio_mem_lattice_of_depth
    (w d S j : ℕ) (x q : F)
    (hx : ord F x = ((-(S : ℤ)) : WithTop ℤ))
    (hq : q ∈ lattice F (-(w : ℤ) - (d : ℤ)))
    (hshift : j + w + d ≤ S) :
    q / x ∈ lattice F (j : ℤ) := by
  have hinv : x⁻¹ ∈ lattice F (S : ℤ) := by
    rw [mem_lattice, ord_inv, hx]
    simp
  have hprod := mul_mem_lattice F hq hinv
  have hdepth : (j : ℤ) ≤ -(w : ℤ) - (d : ℤ) + (S : ℤ) := by omega
  simpa only [div_eq_mul_inv] using lattice_antitone F hdepth hprod

/-- The actual finite local constant is the single stationary value after
the scalar shift. All character values used in the deduction follow from
the full quadratic restriction and the displayed depth assumptions. -/
theorem deltaFinite_eq_scalar_shift_even
    (theta : LocalQuasiCharData F) (psi : LocalAddCharData F)
    (w d S j r : ℕ)
    (hm : theta.conductor = 2 * r) (hlarge : 1 < theta.conductor)
    (hpsi : psi.conductor = (w : ℤ) - 1)
    (x alpha : Fˣ) (q : F) (halpha : (alpha : F) = (x : F) + q)
    (halphaOrd : ord F (alpha : F) =
      ((-((theta.conductor : ℤ) + psi.conductor)) : WithTop ℤ))
    (hx : ord F (x : F) = ((-(S : ℤ)) : WithTop ℤ))
    (hq : q ∈ lattice F (-(w : ℤ) - (d : ℤ)))
    (h2 : ord F (2 : F) = 0) (hj : 0 < j) (hjr : j ≤ r)
    (hshift : j + w + d ≤ S) (hd : d < 2 * j)
    (hquad : ∀ u : Fˣ, u ∈ unitFiltration F j →
      theta.character u = psi.character
        ((alpha : F) * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)))
    (Gamma : AdmissibleGamma F theta psi) :
    deltaFinite theta psi Gamma =
      (theta.character x : ℂ)⁻¹ * (psi.character (x : F) : ℂ) *
        (psi.character (-(q ^ 2 / (2 * (x : F)))) : ℂ) := by
  have hlinear := StationaryQuadraticConductor.quadratic_linearization_restrict
    F theta.character psi.character psi.conductor psi.isConductor
    theta.conductor j r hjr (by omega) (by omega) (alpha : F) halphaOrd h2 hquad
  rw [StationaryEvenLocalConstant.deltaFinite_eq_linearizer_even
    F theta psi r hm hlarge alpha halphaOrd hlinear Gamma]
  have hqx := ratio_mem_lattice_of_depth F w d S j (x : F) q hx hq hshift
  have hdepth : (1 : ℤ) ≤ 2 * (S : ℤ) - 2 * (w : ℤ) - 3 * (d : ℤ) := by omega
  exact StationaryScalarShift.scalar_shift_of_depth_complex
    F theta.character psi w d S j hj hpsi x alpha q halpha h2 hx hq hdepth hqx hquad

end GL3LLC.StationaryOneTermEvaluation
