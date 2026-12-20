import GL3LLC.StationaryOddLocalConstant
import GL3LLC.StationaryOneTermEvaluation

/-!
# The odd stationary evaluation after the scalar shift

The displacement coefficient disappears from every term of the actual
residual quadratic sum at the additive conductor. The scalar shift then
gives the elementary factor and the negative quadratic correction.
-/

namespace GL3LLC.StationaryGaussianEvaluation

open LanglandsFirstMainLemma
open scoped BigOperators

noncomputable section

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A sufficiently deep displacement of the quadratic coefficient is
invisible at every integral lift of a residue class. -/
theorem residual_quadratic_phase_eq_of_shift
    (psi : LocalAddCharData F) (w d r : ℕ)
    (hpsi : psi.conductor = (w : ℤ) - 1)
    (x alpha q : F) (halpha : alpha = x + q)
    (hq : q ∈ lattice F (-(w : ℤ) - (d : ℤ)))
    (h2 : ord F (2 : F) = 0) (hd : d < 2 * r)
    (delta : Fˣ) (hdelta : ord F (delta : F) = ((r : ℤ) : WithTop ℤ))
    (z : F) (hz : z ∈ lattice F 0) :
    psi.character (alpha * (delta : F) ^ 2 * z ^ 2 / 2) =
      psi.character (x * (delta : F) ^ 2 * z ^ 2 / 2) := by
  have hdeltaMem : (delta : F) ∈ lattice F (r : ℤ) := by
    rw [mem_lattice, hdelta]
  have hdelta2 : (delta : F) ^ 2 ∈ lattice F (2 * (r : ℤ)) := by
    simpa only [pow_two, two_mul] using mul_mem_lattice F hdeltaMem hdeltaMem
  have hz2 : z ^ 2 ∈ lattice F 0 := by
    simpa only [pow_two, zero_add] using mul_mem_lattice F hz hz
  have hinv2 : (2 : F)⁻¹ ∈ lattice F 0 := by
    rw [mem_lattice, ord_inv, h2]
    simp
  have hterm : (delta : F) ^ 2 * z ^ 2 / 2 ∈ lattice F (2 * (r : ℤ)) := by
    simpa only [div_eq_mul_inv, add_zero] using
      mul_mem_lattice F (mul_mem_lattice F hdelta2 hz2) hinv2
  have herr : psi.character (q * ((delta : F) ^ 2 * z ^ 2 / 2)) = 1 := by
    apply psi.isConductor.trivial
    apply lattice_antitone F (show -psi.conductor ≤
        -(w : ℤ) - (d : ℤ) + 2 * (r : ℤ) by rw [hpsi]; omega)
    exact mul_mem_lattice F hq hterm
  have hid : alpha * (delta : F) ^ 2 * z ^ 2 / 2 =
      x * (delta : F) ^ 2 * z ^ 2 / 2 + q * ((delta : F) ^ 2 * z ^ 2 / 2) := by
    rw [halpha]
    ring
  rw [hid, ContinuousAddChar.map_add_eq_mul, herr, mul_one]

/-- The actual finite local constant at odd conductor is the elementary
stationary factor, the residual quadratic-sum phase, and the scalar
correction. Every value follows from the quadratic restriction and depths. -/
theorem deltaFinite_eq_scalar_shift_odd
    (theta : LocalQuasiCharData F) (psi : LocalAddCharData F)
    (w d S j r : ℕ)
    (hm : theta.conductor = 2 * r + 1) (hlarge : 1 < theta.conductor)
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
    (Gamma : AdmissibleGamma F theta psi)
    (delta : Fˣ) (hdelta : ord F (delta : F) = ((r : ℤ) : WithTop ℤ)) :
    letI := residueFieldFintype F
    deltaFinite theta psi Gamma =
      (theta.character x : ℂ)⁻¹ * (psi.character (x : F) : ℂ) *
        phase (∑ z : ResidueField F,
          (psi.character ((x : F) * (delta : F) ^ 2 *
            (teichmuller F z : F) ^ 2 / 2) : ℂ)) *
        (psi.character (-(q ^ 2 / (2 * (x : F)))) : ℂ) := by
  letI := residueFieldFintype F
  have hquadR : ∀ u : Fˣ, u ∈ unitFiltration F r →
      theta.character u = psi.character
        ((alpha : F) * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2)) := by
    intro u hu
    exact hquad u (unitFiltration_antitone F hjr hu)
  rw [StationaryOddLocalConstant.deltaFinite_eq_quadratic_odd
    F theta psi r hm hlarge alpha halphaOrd h2 hquadR Gamma delta hdelta]
  have hqx := StationaryOneTermEvaluation.ratio_mem_lattice_of_depth
    F w d S j (x : F) q hx hq hshift
  have hdepth : (1 : ℤ) ≤ 2 * (S : ℤ) - 2 * (w : ℤ) - 3 * (d : ℤ) := by omega
  have hshiftValue := StationaryScalarShift.scalar_shift_of_depth_complex
    F theta.character psi w d S j hj hpsi x alpha q halpha h2 hx hq hdepth hqx hquad
  have hsum :
      (∑ z : ResidueField F,
        (psi.character ((alpha : F) * (delta : F) ^ 2 *
          (teichmuller F z : F) ^ 2 / 2) : ℂ)) =
      ∑ z : ResidueField F,
        (psi.character ((x : F) * (delta : F) ^ 2 *
          (teichmuller F z : F) ^ 2 / 2) : ℂ) := by
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg (fun u : ℂˣ => (u : ℂ))
      (residual_quadratic_phase_eq_of_shift F psi w d r hpsi
        (x : F) (alpha : F) q halpha hq h2 (by omega) delta hdelta
        (teichmuller F z : F) ((mem_lattice_zero_iff F).2 (teichmuller F z).property))
  rw [hshiftValue, hsum]
  ring

end
end GL3LLC.StationaryGaussianEvaluation
