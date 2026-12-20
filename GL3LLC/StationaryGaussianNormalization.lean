import GL3LLC.StationaryGaussianFactor
import LanglandsFirstMainLemma.Delta.ResidueFormula
import LanglandsFirstMainLemma.FiniteField.QuadraticPhase

/-!
# Positive square-root normalization of the residual quadratic sum

An exact coefficient order constructs a nontrivial residue-field character.
The existing nondegenerate quadratic Gauss-sum norm theorem then identifies
the total phase with the manuscript's positive square-root normalization.
-/

namespace GL3LLC.StationaryGaussianNormalization

open LanglandsFirstMainLemma
open scoped BigOperators

noncomputable section

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Exact coefficient order gives the norm and positive square-root
normalization of the actual quadratic sum over Teichmuller lifts. -/
theorem residual_quadratic_sum_normalization
    (psi : LocalAddCharData F)
    (hchar : ringChar (ResidueField F) ≠ 2)
    (h2 : ord F (2 : F) = 0)
    (b : F) (hb : ord F b = ((-(psi.conductor + 1) : ℤ) : WithTop ℤ)) :
    letI := residueFieldFintype F
    let G := ∑ z : ResidueField F,
      (psi.character (b * (teichmuller F z : F) ^ 2 / 2) : ℂ)
    ‖G‖ = Real.sqrt (residueCard F : ℝ) ∧
      phase G = (Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ * G := by
  letI := residueFieldFintype F
  dsimp only
  have hb0 : b ≠ 0 := (ord_ne_top_iff F).1 (by rw [hb]; simp)
  have h2ne : (2 : F) ≠ 0 := (ord_ne_top_iff F).1 (by rw [h2]; simp)
  let gamma : Fˣ := Units.mk0 (b / 2)⁻¹ (inv_ne_zero (div_ne_zero hb0 h2ne))
  have hgamma : ord F (gamma : F) = ((psi.conductor + 1 : ℤ) : WithTop ℤ) := by
    change ord F (b / 2)⁻¹ = _
    rw [ord_inv, ord_div, hb, h2]
    simp
  let psiBar := residualAddChar F psi gamma hgamma
  have hpsiBar : psiBar ≠ 1 := residualAddChar_ne_one F psi gamma hgamma
  have hcharK : ringChar (ResidueField F) ≠ 2 := hchar
  have h2K : (2 : ResidueField F) ≠ 0 := Ring.two_ne_zero hcharK
  have hsum : quadraticSum psiBar (2 : ResidueField F) 0 =
      ∑ z : ResidueField F,
        (psi.character (b * (teichmuller F z : F) ^ 2 / 2) : ℂ) := by
    unfold quadraticSum
    apply Finset.sum_congr rfl
    intro z _
    simp only [div_self h2K, one_mul, zero_mul, add_zero]
    change (psi.character ((teichmuller F (z ^ 2) : F) / (gamma : F)) : ℂ) = _
    congr 2
    simp only [map_pow, Subring.coe_pow]
    dsimp [gamma]
    rw [div_inv_eq_mul]
    ring
  have hnorm := quadraticSum_norm hcharK hpsiBar h2K (0 : ResidueField F)
  have hne := quadraticSum_ne_zero hcharK hpsiBar h2K (0 : ResidueField F)
  rw [hsum] at hnorm hne
  have hnorm' :
      ‖∑ z : ResidueField F,
        (psi.character (b * (teichmuller F z : F) ^ 2 / 2) : ℂ)‖ =
      Real.sqrt (residueCard F : ℝ) := hnorm
  refine ⟨hnorm', ?_⟩
  rw [phase_of_ne_zero hne, hnorm', div_eq_mul_inv, mul_comm]

/-- The coefficient in the stationary Gaussian has exactly the predecessor
order of the additive conductor, so its phase has the explicit positive
square-root normalization. -/
theorem stationary_gaussian_normalization
    (psi : LocalAddCharData F) (w S : ℕ) (hSw : w ≤ S)
    (hpsi : psi.conductor = (w : ℤ) - 1)
    (hchar : ringChar (ResidueField F) ≠ 2) (h2 : ord F (2 : F) = 0)
    (x pi : F) (hx : ord F x = ((-(S : ℤ) : ℤ) : WithTop ℤ))
    (hpi : ord F pi = 1) :
    letI := residueFieldFintype F
    let G := ∑ z : ResidueField F,
      (psi.character (x * pi ^ (S - w) * (teichmuller F z : F) ^ 2 / 2) : ℂ)
    ‖G‖ = Real.sqrt (residueCard F : ℝ) ∧
      phase G = (Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ * G := by
  have hb : ord F (x * pi ^ (S - w)) =
      ((-(psi.conductor + 1) : ℤ) : WithTop ℤ) := by
    rw [ord_mul, hx, ord_pow, hpi, hpsi]
    change ((-(S : ℤ) : ℤ) : WithTop ℤ) + (S - w) • ((1 : ℤ) : WithTop ℤ) = _
    rw [← WithTop.coe_nsmul, ← WithTop.coe_add]
    congr 1
    simp only [nsmul_eq_mul, mul_one]
    omega
  exact residual_quadratic_sum_normalization F psi hchar h2
    (x * pi ^ (S - w)) hb

/-- The actual stationary Gaussian is the positive-square-root normalized
finite quadratic sum in the even Swan-conductor branch. -/
theorem stationaryGaussian_eq_normalized_even
    (psi : LocalAddCharData F) (w S : ℕ) (hSw : w ≤ S)
    (heven : Even (S - w)) (hpsi : psi.conductor = (w : ℤ) - 1)
    (hchar : ringChar (ResidueField F) ≠ 2) (h2 : ord F (2 : F) = 0)
    (x : F) (pi : ringOfIntegers F)
    (hx : ord F x = ((-(S : ℤ)) : WithTop ℤ))
    (hpi : (ValuativeRel.valuation F).IsUniformizer (pi : F)) :
    letI := residueFieldFintype F
    StationaryGaussianFactor.stationaryGaussian F psi pi (S - w) x =
      (Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ *
        ∑ z : ResidueField F,
          (psi.character (x * (pi : F) ^ (S - w) *
            (teichmuller F z : F) ^ 2 / 2) : ℂ) := by
  rw [StationaryGaussianFactor.stationaryGaussian_of_even F psi pi heven]
  exact (stationary_gaussian_normalization F psi w S hSw hpsi hchar h2 x
    (pi : F) hx (ord_uniformizer F hpi)).2

end
end GL3LLC.StationaryGaussianNormalization
