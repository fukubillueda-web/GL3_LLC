import GL3LLC.FourierSmallRestriction
import GL3LLC.FourierLargeComparison
import GL3LLC.SupercuspidalDescriptions
import GL3LLC.StandardWeilL

/-!
# Equal-characteristic comparison in Laurent coordinates

The explicit Fourier representation matches the adapted automorphic
model. The comparison uses the large deformation and the two tame
covers. The last corollaries apply the graph description only after
the determinant and twisted factors have been identified.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries Polynomial GL3LLC.CloseFields GL3LLC.Fourier
namespace GL3LLC.Fourier
open AffineEtale RankThree GodementJacquet Section17Supercuspidal CompactInducedLine
open WittPolar LaurentEmbedding LaurentEmbedding.Extension

noncomputable section

variable {k : Type} [Field k] [Finite k] [CharP k 3]

variable (T : k⸨X⸩) (hT : 0 < T.order) (h3 : T.order = 3)
  (m : ℕ) (hp : ¬ 3 ∣ m) (c : kˣ) (β : k⸨X⸩)
  (hprod : T * β = criticalB m c) (ξ : ContinuousQuasiChar k⸨X⸩)
  (I : Subgroup (Group3 k⸨X⸩)) (χ : I →* ℂˣ)
  (ht : CubicAdapted T hT h3 m β ξ I χ)

include ht

theorem laurent_comparison :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      (parameter m hp c Γ hΓ).det = scalarLine T hT ξ ∧
        Match (laurentPsi k) (model I χ hs).cls (parameter m hp c Γ hΓ).cls :=
  comparison_of_small_restriction T hT h3 m hp c β hprod ξ I χ ht small_restriction

/-- All character twists and complex arguments, including the
change of additive character and both standard L-factors. -/
theorem equal_characteristic_comparison :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      let R := parameter m hp c Γ hΓ
      let a := (model I χ hs).cls
      LocalWeil.Irreducible k⸨X⸩ R.rep ∧ Module.finrank ℂ R.rep = 3 ∧
      R.det = scalarLine T hT ξ ∧ a.Scalar (scalarLine T hT ξ) ∧
      (∀ ψ : LocalAddCharData k⸨X⸩, StandardMatch ψ a R.cls) ∧
      ∀ (ν : ContinuousQuasiChar k⸨X⸩) (Φ : LocalWeil.W k⸨X⸩) (s : ℂ),
        (R.cls.twist ν).standardL Φ s = 1 ∧ (a.twist ν).standardL s = 1 := by
  obtain ⟨hΓ,hs,hd,hm⟩ := laurent_comparison T hT h3 m hp c β hprod ξ I χ ht
  have h := (standardMatch_iff _ (laurentPsi_conductor k) _ _).mpr hm
  refine ⟨hΓ,hs,(parameter _ _ _ _ hΓ).irr,(parameter _ _ _ _ hΓ).dim,hd,?_,
    fun ψ => h.change ψ,fun ν Φ s => ⟨WeilClass.standardL_twist _ ν Φ s,
      AutoClass.standardL_eq_one _ s⟩⟩
  rw [← hd]
  exact h.1

/-- Image of every character twist of an adapted Laurent model. -/
theorem correspondence_image (e : AutoClass k⸨X⸩ ≃ WeilClass k⸨X⸩) (he : Correspondence k⸨X⸩ e) :
    let Γ := gamma m hp β (product_ne_zero T m c β hprod) ξ
    ∃ (hΓ : sw Γ = m) (hs : IsSupercuspidal (rep I χ)),
      ∀ ν : ContinuousQuasiChar k⸨X⸩,
        e ((model I χ hs).cls.twist ν) = (parameter m hp c Γ hΓ).cls.twist ν := by
  obtain ⟨hΓ,hs,_,hm⟩ := laurent_comparison T hT h3 m hp c β hprod ξ I χ ht
  exact ⟨hΓ,hs,fun ν => (he.match_iff (laurentPsi_conductor k) _ _).mp (hm.twist ν)⟩

end
end GL3LLC.Fourier
