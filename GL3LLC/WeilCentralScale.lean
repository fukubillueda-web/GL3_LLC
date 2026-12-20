import GL3LLC.HighTwistRestriction
import LanglandsFirstMainLemma.Delta.Elementary

/-!
# Change of additive character on the Weil side

Tate §3.6, as stated by Gan–Gross–Prasad, Astérisque 346 (2012),
§5 p. 16, for a representation of the Weil group, with the self-dual
measure in each central value.
https://smf.emath.fr/system/files/filepdf/smf_ast_1-109.pdf
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CubicInductionConstant

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Central scaling with the determinant given via geometric reciprocity. -/
axiom central_additive_scale (V : FDRep ℂ (W F)) (hs : smooth F V)
    (ω : ContinuousQuasiChar F) (hω : determinantCharacter V = lift F ω)
    (ψ : LocalAddCharData F) (c : Fˣ) :
    central F V (scaleAddCharData F ψ c) = ω c * central F V ψ

theorem central_scale_at (V : FDRep ℂ (W F)) (hs : smooth F V)
    (ψ : LocalAddCharData F) (g : W F) :
    central F V (scaleAddCharData F ψ (recMap F g)) =
      determinantCharacter V g * central F V ψ := by
  obtain ⟨ω,hω⟩ := determinant_lift F V hs
  rw [central_additive_scale V hs ω hω, hω, lift_apply]

end GL3LLC.LocalWeil
