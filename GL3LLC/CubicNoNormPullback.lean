import GL3LLC.StrictCubicCentral

/-!
# Excluding norm pullbacks by twisting

A character pulled back from the base field would admit a twist of
conductor zero. The explicit conductor formulas for the deep and strict
ranges give positive conductor for every twist of the corrected character.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicNoNormPullback

open CubicInductionConstant CubicResidueData CubicStationaryArithmetic
open ArtinTraceCharacter ResidualCharThree ManuscriptCorrectionCharacter

section

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Module.Finite F E] [IsTopologicalRing F] [IsModuleTopology F E]

/-- Exact conductors of all twists of the inducing character by norm pullbacks. -/
def TwistConductors (m w : ℕ) (χ : ContinuousQuasiChar E) : Prop :=
  ∀ ν : LocalQuasiCharData F, IsMultiplicativeConductor E (χ * ν.character.compNorm)
    (S m (ν.conductor - 1) - w + 1)

/-- The inverse of a putative base character would cancel the inducing
character, contradicting nontriviality on the preceding unit layer. -/
theorem not_norm_of_twistConductors (m w : ℕ) (χ : ContinuousQuasiChar E)
    (h : TwistConductors F E m w χ) :
    ∀ ψ : ContinuousQuasiChar F, ψ.compNorm ≠ χ := by
  intro ψ hψ
  apply (h (canonicalLocalQuasiCharData F ψ⁻¹)).not_trivialOnPredecessor
  intro u _
  rw [← hψ]
  simp

private theorem conductor_of_twist_data (χ : ContinuousQuasiChar E)
    (δ : ContinuousQuasiChar F) (ν : LocalQuasiCharData F)
    (θ : LocalQuasiCharData E) (n : ℕ)
    (heq : θ.character = χ * (ν.character * δ).compNorm) (hcond : θ.conductor = n) :
    IsMultiplicativeConductor E ((χ * δ.compNorm) * ν.character.compNorm) n := by
  rw [mul_assoc, ← hcond]
  rw [mul_comm ν.character δ] at heq
  change IsMultiplicativeConductor E (χ * (δ * ν.character).compNorm) θ.conductor
  rw [← heq]
  exact θ.isConductor

variable [ValuativeExtension F E] [Algebra.IsSeparable F E]

/-- In the deep range the discriminant-corrected character satisfies the
conductor formula for every base character. -/
theorem deep_twistConductors
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (m w : ℕ) (hw : 0 < w) (hdeep : 3 * w < m) (hprime : ¬ 3 ∣ m)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (xi : ContinuousQuasiChar E) (beta : E)
    (hbeta : ord E beta = ((-(m : ℤ)) : WithTop ℤ))
    (hxi : ∀ u : Eˣ, u ∈ unitFiltration E ((m + 1 - w) / 2) →
      xi u = (traceAddCharData F E psi).character
        (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) :
    TwistConductors F E m w (xi * (discriminantDet F E).compNorm) := by
  intro ν
  obtain ⟨_, _, θ, _, _, _, _, heq, hcond, _⟩ :=
    CubicDeepStationary.exists_deep_central_formulas F E hdeg hres hchar m w hw hdeep
      hprime pi hpi hderiv psi hpsi xi beta hbeta hxi ν
  exact conductor_of_twist_data F E xi (discriminantDet F E) ν θ _ heq hcond

end

/-- In the strict range a single correction works for every inducing
character satisfying the quadratic restriction and every base twist. -/
theorem exists_strict_twistConductors
    (F E : Type) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    [IsTopologicalRing F] [IsModuleTopology F E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w m : ℕ) (hmw : 2 * w < m) (hm3w : m < 3 * w) (hprime : ¬ 3 ∣ m)
    (psi0 : FiniteAddChar (ZMod 3))
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
        (((w : ℤ) + 2) : WithTop ℤ))
    (a : ResidueField E) (ha : a ≠ 0)
    (hcompat : ∀ z : ResidueField F, absoluteTraceAddCharThree (ResidueField E) psi0
      (commonResidue F E hdeg hres z) = basePsi F psi hpsi z) :
    let psiE := traceAddCharData F E psi
    let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
    ∃ k : ContinuousQuasiChar E,
      (∀ t : Fˣ, k (Units.map (algebraMap F E).toMonoidHom t) = 1) ∧
      k (normalizedBetaUnit E pi hpi a ha (m : ℤ)) = 1 ∧
      ∀ xi : ContinuousQuasiChar E,
      (∀ u : Eˣ, u ∈ unitFiltration E (jmin m w) →
        (xi * k) u = psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) →
      TwistConductors F E m w ((xi * k) * (discriminantDet F E).compNorm) := by
  obtain ⟨k, _, hkF, hkb, hcalc⟩ :=
    StrictCubicKappa.exists_strict_central_formulas F E hdeg hres hchar w m hmw hm3w
      hprime psi0 psi hpsi pi hpi hderiv a ha hcompat
  refine ⟨k, hkF, hkb, ?_⟩
  intro xi hxi ν
  obtain ⟨_, θ, _, _, _, _, heq, hcond, _⟩ := (hcalc xi hxi).2 ν
  exact conductor_of_twist_data F E (xi * k) (discriminantDet F E) ν θ _ heq hcond

end GL3LLC.CubicNoNormPullback
