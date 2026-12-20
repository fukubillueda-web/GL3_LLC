import GL3LLC.FourierPolynomialPole
import GL3LLC.FourierComponentMaps
import GL3LLC.WittGhost

/-!
# Cohomology of an Artin–Schreier polynomial on the affine line

We use the Grothendieck–Ogg–Shafarevich formula on the extension by
zero to the projective line. For injectivity only the degree-zero term
at the missing point is required. Surjectivity follows by applying the
dimension calculation to the dual polynomial.
-/

open LanglandsFirstMainLemma
open scoped LaurentSeries GL3LLC.CloseFields GL3LLC.Fourier Polynomial
namespace GL3LLC.Fourier.Component
open WittPolar
noncomputable section

/-- Geometric cohomology over the fixed coefficient field. -/
structure Groups where
  compact : ℕ → FGModuleCat.{0} ℂ
  ordinary : FGModuleCat.{0} ℂ
  can : compact 1 →ₗ[ℂ] ordinary

variable {K : Type} [Field K] [Finite K] [CharP K 3] (p : K[X])

theorem as_line (f : K⸨X⸩) : IsCharacter (last 0 f) (asChar K f) := by
  rw [← character_last 0 f]
  exact character_spec _

/-- No wild inertia fixed vector for the line at infinity, written
using reciprocity for the principal units. -/
def NoFixed (χ : ContinuousQuasiChar K⸨X⸩) : Prop :=
  ∀ x : ℂ, (∀ u ∈ unitFiltration K⸨X⸩ 1,
    ((χ u : ℂˣ) : ℂ) * x = x) → x = 0

theorem no_fixed (hp : 0 < p.natDegree) (h3 : ¬ 3 ∣ p.natDegree) : NoFixed (asChar K (infinityPhase p)) := by
  intro x hx
  by_contra h
  have he : QuasiCharTrivialOnUnitFiltration K⸨X⸩ (asChar K (infinityPhase p)) 1 := by
    intro u hu
    exact Units.ext (mul_right_cancel₀ h ((hx u hu).trans (one_mul x).symm))
  have := (infinityPhase_conductor p hp h3).minimal 1 he
  omega

namespace Classical

/-- The groups of AS(p), with the compact-support comparison in degree one. -/
axiom affineLine {K : Type} [Field K] [Finite K] [CharP K 3] (p : K[X]) : Groups

/-- Deligne, Weil I, (2.10)(i). -/
axiom affine_zero (p : K[X]) :
  Module.finrank ℂ ((affineLine p).compact 0) = 0

/-- Deligne, Weil I, (2.10)(ii). For lines the geometric coinvariants
vanish as soon as wild inertia acts nontrivially. -/
axiom affine_top (p : K[X]) (χ : ContinuousQuasiChar K⸨X⸩)
    (hχ : IsCharacter (last 0 (infinityPhase p)) χ) (hn : NoFixed χ) :
  Module.finrank ℂ ((affineLine p).compact 2) = 0

/-- Laumon (1987), 2.2.1.2, on P¹ with generic rank one, stalk zero
at the rational point at infinity, and no other singularities. -/
axiom gos (p : K[X]) (χ : ContinuousQuasiChar K⸨X⸩)
    (hχ : IsCharacter (last 0 (infinityPhase p)) χ) :
  let H := affineLine p
  (Module.finrank ℂ (H.compact 0) : ℤ) - (Module.finrank ℂ (H.compact 1) : ℤ) +
    (Module.finrank ℂ (H.compact 2) : ℤ) =
    2 - (1 + (sw χ : ℤ))

/-- The boundary exact sequence for j : A¹ → P¹. Its preceding
term in degree zero consists of local inertia invariants. -/
axiom boundary (p : K[X]) (χ : ContinuousQuasiChar K⸨X⸩)
    (hχ : IsCharacter (last 0 (infinityPhase p)) χ) (hn : NoFixed χ) :
  Function.Injective (affineLine p).can

/-- Deligne, Weil I, (2.8), with the dual line AS(-p). -/
axiom duality (p : K[X]) :
  Module.finrank ℂ (affineLine p).ordinary =
    Module.finrank ℂ ((affineLine (-p)).compact 1)

end Classical

open Classical

theorem affine_dimension (hp : 0 < p.natDegree) (h3 : ¬ 3 ∣ p.natDegree) :
    Module.finrank ℂ ((affineLine p).compact 1) = p.natDegree - 1 := by
  have h := gos p _ (as_line _)
  dsimp only at h
  rw [affine_zero,affine_top p _ (as_line _) (no_fixed p hp h3),sw,
    infinityPhase_conductor_eq p hp h3] at h
  omega

theorem affine_clean (hp : 0 < p.natDegree) (h3 : ¬ 3 ∣ p.natDegree) :
    Function.Bijective (affineLine p).can := by
  have hi := boundary p _ (as_line _) (no_fixed p hp h3)
  have hd : Module.finrank ℂ ((affineLine p).compact 1) =
      Module.finrank ℂ (affineLine p).ordinary := by
    rw [duality,affine_dimension p hp h3,affine_dimension (-p)
      (by rwa [Polynomial.natDegree_neg]) (by rwa [Polynomial.natDegree_neg]),
      Polynomial.natDegree_neg]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def Groups.Clean (H : Groups) (d : ℕ) : Prop :=
  Function.Bijective H.can ∧ Module.finrank ℂ (H.compact 1) = d

theorem quadratic_component (α β γ : K) (hα : α ≠ 0) :
    (affineLine (Polynomial.C α * Polynomial.X^2 + Polynomial.C β * Polynomial.X +
      Polynomial.C γ)).Clean 1 := by
  have hd := Component.natDegree_quadratic α β γ hα
  exact ⟨affine_clean _ (by rw [hd]; decide) (by rw [hd]; decide),
    (affine_dimension _ (by rw [hd]; decide) (by rw [hd]; decide)).trans (by rw [hd])⟩

theorem quartic_component (t : K) :
    (affineLine (Polynomial.X^4 + Polynomial.C t * Polynomial.X^2)).Clean 3 := by
  have hd := natDegree_quartic t
  exact ⟨affine_clean _ (by rw [hd]; decide) (by rw [hd]; decide),
    (affine_dimension _ (by rw [hd]; decide) (by rw [hd]; decide)).trans (by rw [hd])⟩

end
end GL3LLC.Fourier.Component
