import GL3LLC.FiniteGaussNorm
import GL3LLC.FourierJetTrace
import GL3LLC.FourierWeilLine

/-!
# Finite rank-one formula and the trace coefficient for dt

The local convention for the additive conductor in FML is the
negative of the lattice exponent. Thus the admissible denominator
has order a(χ) plus the FML conductor. In particular for dt the
order is a(χ).
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier
open LocalWeil EpsilonPower FiniteGaloisRepresentations FourierNewton

noncomputable section

section Local

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (χ : LocalQuasiCharData F) (ψ : LocalAddCharData F) (γ : AdmissibleGamma F χ ψ)

theorem gauss_norm (hχ : 0 < χ.conductor) :
    (‖finiteGaussSum χ ψ γ‖ : ℂ) = (residueCard F : ℂ) ^ ((χ.conductor:ℂ) / 2) := by
  have h : ‖finiteGaussSum χ ψ γ‖ =
      (residueCard F : ℝ)^((χ.conductor:ℝ) / 2) := by
    rw [div_eq_mul_one_div,Real.rpow_natCast_mul (by positivity),← Real.sqrt_eq_rpow,
      ← finiteGaussSum_norm_sq F χ ψ γ hχ,Real.sqrt_sq (norm_nonneg _)]
  rw [h,Complex.ofReal_cpow (by positivity)]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat]

/-- The finite formula with the positive power on the left. -/
theorem rank_one_finite (hχ : 0 < χ.conductor) :
    (residueCard F : ℂ) ^ ((χ.conductor:ℂ) / 2) * deltaFinite χ ψ γ =
      (χ.character γ.val : ℂ) * finiteGaussSum χ ψ γ := by
  have h := finiteGaussSum_ne_zero χ ψ γ
  rw [← gauss_norm F χ ψ γ hχ, deltaFinite, phase_of_ne_zero h, mul_left_comm,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

/-- Lemma (rank-one-finite-formula) for any local field. -/
theorem rank_one_finite_formula (hχ : 0 < χ.conductor) :
    deltaFinite χ ψ γ =
      (χ.character γ.val : ℂ) * (residueCard F : ℂ) ^ (-((χ.conductor:ℂ) / 2)) *
        finiteGaussSum χ ψ γ := by
  rw [Complex.cpow_neg,mul_comm (χ.character γ.val : ℂ),mul_assoc,
    ← rank_one_finite F χ ψ γ hχ,inv_mul_cancel_left₀]
  rw [← gauss_norm F χ ψ γ hχ]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (finiteGaussSum_ne_zero χ ψ γ))

/-- The second functional in the manuscript, including the negative
geometric Frobenius acting on the inertia invariants. -/
def numerical (V : FDRep ℂ (W F)) (φ : LocalAddCharData F) (g : W F) : ℂ :=
  (residueCard F : ℂ) ^ ((artinConductor F V : ℂ)/2) * (central F V φ : ℂ) *
    LinearMap.det (-inertiaFixedAction F V g)

theorem numerical_eq (V : FDRep ℂ (W F)) (hψ : ψ.conductor = 0) (g : W F) :
    numerical F V ψ g =
      LinearMap.det (-inertiaFixedAction F V g) * epsilon F V ψ 0 := by
  rw [numerical,epsilon,power,hψ,mul_zero,add_zero,Int.cast_natCast,sub_zero,
    ← div_eq_mul_one_div]
  ring

theorem numerical_line (g : W F) :
    numerical F (lineRep (lift F χ.character)) ψ g =
      (residueCard F : ℂ) ^ ((χ.conductor:ℂ)/2) * deltaFinite χ ψ γ *
        (if χ.conductor = 0 then -(χ.character (recMap F g):ℂ) else 1) := by
  rw [numerical,line_artin,line_central F χ ψ γ,line_inertia_det]

end Local

variable {k : Type} [Field k] [Finite k] [Fintype k] [DecidableEq k]
  (χ : LocalQuasiCharData k⸨X⸩) (Ψ : FiniteAddChar k) (hΨ : Ψ ≠ 1)
  (g : W k⸨X⸩) (hg : recMap k⸨X⸩ g = parameterUnit k)

include hg in
/-- The degree Swan+1 coefficient for the reciprocal linear phase.
For a ramified character this is exactly the normalized Tate sum.
For an unramified character the entire value is the inertia correction. -/
theorem linear_numerical :
    traceSum χ Ψ (χ.conductor - 1) 0 (fun _ => 1) =
      numerical k⸨X⸩ (lineRep (lift _ χ.character)) (psiDt k Ψ hΨ) g := by
  let γ := gammaDt k Ψ hΨ χ
  rw [traceSum_linear χ Ψ _ (by omega) _ rfl,
    numerical_line _ _ _ γ, hg]
  by_cases hz : χ.conductor = 0
  · rw [if_pos hz, deltaFinite_conductor_zero _ χ hz, show γ.val = parameterUnit k ^ χ.conductor from rfl,
      hz, Nat.zero_sub,
      linear_unramified χ Ψ hΨ hz]
    simp
  have hp : 0 < χ.conductor := Nat.pos_of_ne_zero hz
  have hc : χ.conductor = χ.conductor - 1 + 1 := by omega
  rw [if_neg hz, mul_one, rank_one_finite _ χ _ γ hp, linear_gauss χ Ψ hΨ _ hc,
    Nat.sub_add_cancel hp, show γ.val = parameterUnit k ^ χ.conductor from rfl, map_pow,
    Units.val_pow_eq_pow_val]

end
end GL3LLC.Fourier
