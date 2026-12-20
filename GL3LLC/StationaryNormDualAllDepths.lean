import GL3LLC.StationaryAboveDepthCompletion

/-!
# A norm-dual stationary coefficient in every cubic depth range

The nontrivial duality branch automatically lies in the strict range m<3w.
Thus the existing finite-duality construction and the zero coefficient
above depth together cover the full range m>=2w of cubic stationary summation.
-/

open LanglandsFirstMainLemma
open GL3LLC.CubicStationaryArithmetic

namespace GL3LLC.StationaryNormDualAllDepths

theorem low_depth_implies_strict_range
    {m w d : ℕ} (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (hj : statDepth m w d ≤ d) : m < 3 * w := by
  have hk := low_stationary_implies_kstar hm hw hmw hprime hj
  have hn := (stationary_basic (d := d) hm hw hmw hprime).1
  have hkm : kstar m w d ≤ d := by rwa [hk] at hj
  have hSm : m ≤ S m d := Nat.le_max_left _ _
  have hSd : 3 * d ≤ S m d := Nat.le_max_right _ _
  have hneq : m ≠ 3 * w := three_not_dvd_neq_three_mul hprime
  unfold nstar at hn
  unfold kstar at hkm
  omega

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E]
  [Module.Free F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E]

/-- The actual norm-dual coefficient exists throughout the stationary
range, and is constructed as zero above the coefficient depth. -/
theorem exists_stationary_norm_dual
    (hdegree : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (m w d : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hmw : 2 * w ≤ m) (hprime : ¬ 3 ∣ m)
    (psiF : LocalAddCharData F) (hcondF : psiF.conductor = -1)
    (psiE : LocalAddCharData E) (hcondE : psiE.conductor = (w : ℤ) - 1)
    (c : F) (hc : ord F c = ((-(d : ℤ)) : WithTop ℤ))
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ)) :
    ∃ q : E, q ∈ lattice E (-((w : ℤ) + d)) ∧
      (∀ x : E, x ∈ lattice E (statDepth m w d : ℤ) →
        psiE.character (q * x) = psiF.character (c * Algebra.norm F x)) ∧
      (d < statDepth m w d → q = 0) := by
  by_cases hj : statDepth m w d ≤ d
  · obtain ⟨q, hq, hdual⟩ := GL3LLC.MixedStrictStationaryQC.exists_strict_qc_separable
      F E hw hmw (low_depth_implies_strict_range hm hw hmw hprime hj)
      hprime hj hdegree hres psiF hcondF psiE hcondE c hc pi hpi
      ((w : ℤ) + 2) rfl hderiv
    exact ⟨q, hq, hdual, by omega⟩
  · have hdj : d < statDepth m w d := by omega
    refine ⟨0, by simp, ?_, fun _ => rfl⟩
    intro x hx
    have h := GL3LLC.StationaryAboveDepthCompletion.norm_phase_trivial_above_coefficient_depth
      F E hres psiF hcondF d (statDepth m w d) hdj c hc x hx
    simpa using h.symm

end GL3LLC.StationaryNormDualAllDepths

