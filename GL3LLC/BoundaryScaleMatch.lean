import GL3LLC.CyclicEpsilonScale
import GL3LLC.BoundaryAutomorphicScale
import GL3LLC.CubicComparison

/-!
# Changing the additive character in a cyclic cubic match

Reciprocity identifies the inducing character and the model character on
base units via the determinant. The scaling formulas therefore multiply
both twisted factors by the same nonzero scalar.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicParameter

open LocalWeil CubicComparison GodementJacquet

variable {F V : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharP (ResidueField F) 3]
  [AddCommGroup V] [Module ℂ V] {m : ℕ}

/-- A cyclic cubic match descends through a unit change of additive character. -/
theorem scale_match (A D : CubicParameter F m) [IsGalois F D.E]
    (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1) (hp : ¬ 3 ∣ m)
    (ρ : Representation ℂ (Group3 F) V) (ξ : ContinuousQuasiChar A.E)
    (hmodel : A.Model ψ ρ ξ) (u : Fˣ) (hu : ord F (u : F) = 0)
    (φ : LocalAddCharData F) (hφ : φ.conductor = -1)
    (hsc : ∀ x, φ.character x = ψ.character ((u : F)⁻¹ * x))
    (χ : ContinuousQuasiChar D.E)
    (h : Matches F A.E φ m ξ ρ (induced F D.E χ)) :
    Matches F A.E ψ m ξ ρ (induced F D.E χ) := by
  obtain ⟨hd, hs, hi, hw, ha, hsw, hρ, hπ, hdet, hω, hε⟩ := h
  have he : χ (Units.map (algebraMap F D.E).toMonoidHom u) = ξ (A.scalarUnits u) := by
    obtain ⟨g, hg⟩ := (reciprocity F).1 u
    have hodd : Odd (Module.finrank F D.E) := by rw [D.degree]; decide
    have h' := hdet g
    rw [determinant_induced_of_odd F D.E hodd χ g, hg] at h'
    exact h'
  refine ⟨hd, hs, hi, hw, ha, hsw, hρ, hπ, hdet, hω, fun ν => ?_⟩
  obtain ⟨hs', hi', hw', ha', hsw', hπ', hε'⟩ := hε ν
  refine ⟨hs', hi', hw', ha', hsw', hπ', fun s => ?_⟩
  have hf := hε' s
  rw [CyclicEpsilonScale.twist_scale F D.E D.degree (ringChar.eq _ 3) ψ φ u hu hsc χ
    ν.character s, A.rescaled_epsilon ψ hψ hp ρ ξ hmodel u hu φ hφ hsc ν.character s,
    he] at hf
  exact mul_left_cancel₀ (inv_ne_zero (ξ (A.scalarUnits u) * ν.character (u^3)).ne_zero) hf

end GL3LLC.CubicParameter
