import GL3LLC.StrictNormalizationAssembly

open scoped BigOperators LaurentSeries PowerSeries

namespace GL3LLC.StrictNormalizationFiniteJetAssembly

/-!
This file supplies the small algebraic bridge which is needed before the
strict-normalization assembly can be used.  The assembly theorem should not
receive equality of the two actual correction-character values as a cited
input: equality follows once both values factor through a common finite jet
and the matched parameter layers have equal jets.

The finite-jet realization and the matched-jet theorem themselves remain
separate inputs.  They are stated here as factorization data, so this result
does not conceal an Iwahori or Bushnell--Henniart assertion.
-/

open GL3LLC.StrictNormalizationAssembly

section

variable {S E J : Type*}
  [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Monoid J]

/--
The finite-jet algebra behind actual correction stability.  `jetClose` is
the only matched-parameter input used by the proof; the two factorization
laws identify the displayed `kappa` maps with one common finite functional.
In particular, the conclusion is not a field of this certificate.
-/
structure CommonJetStabilityData
    (jmin jtop : Nat) (stage : Nat → S)
    (kappa : Nat → S → E → ℂˣ)
    (Match : Nat → E → E → Prop) where
  jet : Nat → S → E → J
  functional : J →* ℂˣ
  factor : ∀ (j : Nat) (s : S) (x : E),
    kappa j s x = functional (jet j s x)
  jetClose : ∀ {j : Nat}, jmin ≤ j → j < jtop → ∀ {x y : E},
    Match j x y →
      jet j (stage j) x = jet (j + 1) (stage (j + 1)) y

/--
Matched finite jets force stability of the actual correction character.
This is the exact cancellation argument needed by
`StrictNormalizationAssembly.ActualCorrectionStability`.
-/
theorem actualCorrectionStability_of_common_jet
    {jmin jtop : Nat} {stage : Nat → S}
    {kappa : Nat → S → E → ℂˣ}
    {Match : Nat → E → E → Prop}
    (P : CommonJetStabilityData (J := J) jmin jtop stage kappa Match) :
    ActualCorrectionStability S jmin jtop stage kappa Match := by
  refine ⟨?_⟩
  intro j hjmin hjtop x y hxy
  rw [P.factor j (stage j) x, P.factor (j + 1) (stage (j + 1)) y,
    P.jetClose hjmin hjtop hxy]

end

end GL3LLC.StrictNormalizationFiniteJetAssembly
