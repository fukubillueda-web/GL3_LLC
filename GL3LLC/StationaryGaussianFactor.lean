import GL3LLC.StationaryOddLocalConstant

/-! # The actual residual Gaussian in cubic stationary summation

At odd Swan conductor the stationary sum has one term. At even Swan
conductor this is the phase of the displayed finite quadratic sum over
the actual residue field, with no independently supplied Gaussian value.
-/

open LanglandsFirstMainLemma
open scoped BigOperators

namespace GL3LLC.StationaryGaussianFactor

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

noncomputable def stationaryGaussian
    (psi : LocalAddCharData E) (pi : ringOfIntegers E) (n : ℕ) (x : E) : ℂ :=
  letI := residueFieldFintype E
  if Even n then
    phase (∑ z : ResidueField E,
      (psi.character (x * (pi : E) ^ n * (teichmuller E z : E) ^ 2 / 2) : ℂ))
  else 1

@[simp]
theorem stationaryGaussian_of_odd
    (psi : LocalAddCharData E) (pi : ringOfIntegers E) {n : ℕ}
    (hn : Odd n) (x : E) : stationaryGaussian E psi pi n x = 1 := by
  have hne : ¬ Even n := by
    rintro ⟨k, hk⟩
    obtain ⟨r, hr⟩ := hn
    omega
  simp [stationaryGaussian, hne]

@[simp]
theorem stationaryGaussian_of_even
    (psi : LocalAddCharData E) (pi : ringOfIntegers E) {n : ℕ}
    (hn : Even n) (x : E) :
    letI := residueFieldFintype E
    stationaryGaussian E psi pi n x =
      phase (∑ z : ResidueField E,
        (psi.character (x * (pi : E) ^ n * (teichmuller E z : E) ^ 2 / 2) : ℂ)) := by
  simp [stationaryGaussian, hn]

end GL3LLC.StationaryGaussianFactor
