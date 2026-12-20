import GL3LLC.FourierComparisonReduction
import GL3LLC.FourierDeterminantFamilies

/-!
# Determinant and local factors above Swan conductor three

Specialize the second determinant line at every precision. Weighted
twists recover the source determinant and remove the common scalar.
Critical normalization identifies the special fibre with the original
Laurent model. No restriction isomorphism is used in the large case.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier
open AffineEtale RankThree GodementJacquet Section17Supercuspidal CompactInducedLine
open WittPolar LaurentEmbedding LaurentEmbedding.Extension

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]

theorem specialize_deformation : DeformationComparison k :=
  fun D => D.match_of_reductions Geometry.Classical.coeff (Geometry.second_symbol_line D)

variable (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (β : k⸨X⸩)
  (hprod : T * β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
  (ht : CubicAdapted T hT h3 m β ξ I χ)

include ht in
/-- Theorem unified-large-conductor-comparison on the given adapted type. -/
theorem unified_large_conductor_comparison (hpos : 3 < m) :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      (parameter m hp c Γ hΓ).det = scalarLine T hT ξ ∧
        Match (laurentPsi k) (model I χ hs).cls (parameter m hp c Γ hΓ).cls :=
  large_comparison specialize_deformation T hT h3 m hp c β hprod ξ I χ ht hpos

include ht in
/-- Only the two small restriction comparisons remain in the Laurent case. -/
theorem comparison_of_small_restriction (hs : SmallRestriction k) :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hπ : IsSupercuspidal (rep I χ)),
      (parameter m hp c Γ hΓ).det = scalarLine T hT ξ ∧
        Match (laurentPsi k) (model I χ hπ).cls (parameter m hp c Γ hΓ).cls :=
  comparison_reduction specialize_deformation hs T hT h3 m hp c β hprod ξ I χ ht

end
end GL3LLC.Fourier
