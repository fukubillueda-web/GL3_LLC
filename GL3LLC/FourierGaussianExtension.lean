import GL3LLC.FourierGaussLift
import GL3LLC.FourierEvaluation
import GL3LLC.FourierUnramified

/-!
# Gaussian lines under constant extension

The signed unnormalized quadratic sum gives the geometric Frobenius value.
The reciprocity class of the parameter has exactly this value, and all
other classes are determined by their signed valuation.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields

namespace GL3LLC.Fourier

open LocalWeil LaurentConstants WittPolar

variable {k K : Type} [Field k] [Finite k] [CharP k 3] [Field K] [Finite K] [CharP K 3]

theorem gaussian_degree (f : k →+* K) :
    gaussian K = gaussian k ^ constDegree f := by
  letI := Fintype.ofFinite k
  letI := Fintype.ofFinite K
  letI := f.toAlgebra
  have h := gauss_lift f 1 one_ne_zero
  rw [map_one] at h
  have hs : (Real.sqrt (Nat.card K : ℝ) : ℂ) =
      (Real.sqrt (Nat.card k : ℝ) : ℂ) ^ constDegree f := by
    change _ = _ ^ Module.finrank k K
    rw [Module.natCard_eq_pow_finrank (K := k), Nat.cast_pow, ← Complex.ofReal_pow]
    congr 1
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (Nat.card k : ℝ) ^ Module.finrank k K by positivity),
      pow_right_comm, Real.sq_sqrt (by positivity)]
  rw [gaussian_eq_G K, gaussian_eq_G k]
  simp only [neg_mul, ← mul_neg]
  rw [hs, h, mul_pow]

/-- Evaluate the line at any Weil element using its reciprocity class. -/
theorem Q_degree (f : k →+* K) (g : W K⸨X⸩) :
    Q K g = (Units.mk0 (gaussian k) (gaussian_ne_zero k) ^ constDegree f) ^
      unitOrder K⸨X⸩ (recMap K⸨X⸩ g) := by
  obtain ⟨ν, hν, hu⟩ := unramified_quasiChar K⸨X⸩ (Q K) (Q_unramified K)
  obtain ⟨u, hu'⟩ := (reciprocity K⸨X⸩).1 (parameterUnit K)
  obtain ⟨t, ht⟩ := (frobenius_degree K⸨X⸩).1
  have he := unramified_frobenius K⸨X⸩ (Q K) (Q_unramified K) u
    (by rw [hu', parameterUnit_ord]) t ht
  have hπ : ν (parameterUnit K) =
      Units.mk0 (gaussian k) (gaussian_ne_zero k) ^ constDegree f := by
    rw [← hu', ← lift_apply, hν, ← inv_inj, ← he]
    apply Units.ext
    rw [Q_arithmetic K t ht, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0, gaussian_degree f]
  rw [← hν, lift_apply, ← hπ]
  refine (congrArg ν (Evaluation.decompose (recMap K⸨X⸩ g))).trans ?_
  rw [map_mul, map_zpow, hu _ ((mem_unitGroup_iff_ord_eq_zero _ _).mpr
    (Evaluation.unitPart_ord _)), mul_one]

/-- The inverse Gaussian line comes from a quasicharacter with zero Swan conductor. -/
theorem inverse_Q (K : Type) [Field K] [Finite K] [CharP K 3] :
    ∃ ν : ContinuousQuasiChar K⸨X⸩, lift K⸨X⸩ ν = (Q K)⁻¹ ∧ sw ν = 0 := by
  have hu : unramified K⸨X⸩ (Q K)⁻¹ := by
    intro g hg
    rw [MonoidHom.inv_apply, Q_unramified K g hg, inv_one]
  obtain ⟨ν, hν, hv⟩ := unramified_quasiChar K⸨X⸩ _ hu
  refine ⟨ν, hν, Nat.sub_eq_zero_of_le ?_⟩
  exact ((canonicalLocalQuasiCharData K⸨X⸩ ν).trivialOnUnitFiltration_iff 1).mp
    (fun u hu' => hv u (unitFiltration_le_unitGroup _ 1 hu'))

end GL3LLC.Fourier
