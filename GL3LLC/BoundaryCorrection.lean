import GL3LLC.BoundaryKappa

/-!
# Existence and normalization of the correction at the endpoint

The stationary construction is available on the closed lower boundary.
At this stage we only use its canonical jets and the character they
define, without any assertion about the base uniformizer.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open CubicResidueData StrictCubicKappa LocalCorrectionCharacter
open ResidualCharThree ArtinTraceCharacter CubicStationaryArithmetic
open StationaryNormalizedCubicKappa ManuscriptCorrectionCharacter

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  {m : ℕ} (A : CubicParameter F m)
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hψ₀ : NormalizedPsi F ψ)
  (hp : ¬ 3 ∣ m) (w : ℕ) (hdiff : A.HasDifferent w)
  (hmw : 2*w ≤ m) (hm3w : m < 3*w)
  (a : ResidueField F) (ha : a ≠ 0) (hn : A.Normalized a)
  (k : ContinuousQuasiChar A.E)

local notation "p₃" => (ringChar.eq (ResidueField F) 3)

include hψ₀ hp hdiff hmw hm3w ha in
theorem exists_corrector_weak : ∃ k : ContinuousQuasiChar A.E, A.IsCorrection ψ hψ w a k :=
  A.exists_corrector_at ψ hψ hψ₀ hp w hdiff hm3w a ha hmw

theorem correction_normalizations (hk : A.IsCorrection ψ hψ w a k) :
    letI := A.char_zero
    k (unitGroupUniformizerUnit A.E A.pi A.uniformizer) = 1 ∧
    (∀ (z : ResidueField A.E) (hz : z ≠ 0), k (teichmullerUnit A.E z hz) = 1) ∧
    (∀ (z : ResidueField A.E) (hz : z ≠ 0) (n : ℤ),
      k (normalizedBetaUnit A.E A.pi A.uniformizer z hz n) = 1) := by
  letI := A.char_zero
  letI := A.residue_three p₃
  obtain ⟨e, he, h3F, h3, hprec, hP, hc, p, hu, W, D, _, _, _, hn', ht, hH, ho, rfl⟩ := hk
  exact ⟨correctionCharacterOnUnits_uniformizer A.E _ _ h3 A.pi A.uniformizer _ _ _ hn' ht hH ho,
    correctionCharacterOnUnits_teichmuller_one A.E _ _ h3 A.pi A.uniformizer _ _ _ hn' ht hH ho,
    kappaBeta_normalizedBeta_one A.E _ _ h3 A.pi A.uniformizer _ _ _ hn' ht hH ho⟩

end GL3LLC.CubicParameter
