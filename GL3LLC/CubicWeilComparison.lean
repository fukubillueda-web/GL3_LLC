import GL3LLC.CubicWeilFactors

/-!
# The rank-three Weil side of the separable comparison

Both ranges give the expressions of eq:general-automorphic-core and
eq:general-automorphic-scalar for every s. The inducing character is
xi in the deep range and xi times the intrinsic correction in the
strict range. The expressions on the right use xi in both cases.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicWeil

open LocalWeil MonomialInduction CubicInductionConstant CubicNoNormPullback
open CubicResidueData CubicTwistResidue CubicStationaryArithmetic ArtinTraceCharacter
open EpsilonPower ResidualCharThree ManuscriptCorrectionCharacter

noncomputable section

section Common

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The two expressions evaluated with a specified coefficient c and
the unit x representing beta+c. The scalar formula is independent of
the admissible denominator by lineEpsilon_independent. -/
def FormulasAt (m : ℕ) (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (xi : ContinuousQuasiChar E) (beta : E) (a : ResidueField F)
    (nu : LocalQuasiCharData F) (c : F) (x : Eˣ) (factor : ℂ → ℂ) : Prop :=
  letI := residueFieldFintype F
  let d := nu.conductor - 1
  (3 * d < m → ∀ s : ℂ, factor s =
    (xi x : ℂ)⁻¹ * (nu.character (normUnits F E x) : ℂ)⁻¹ *
    (psi.character (Algebra.trace F E beta + 3 * c) : ℂ) *
    (if Even m then CubicQuadraticGauss.G (ResidueField F) (basePsi F psi hpsi) a else 1) *
    power F (m : ℤ) s) ∧
  (m < 3 * d → ∃ u : Fˣ, (u : F) = c ∧
    ∀ (GammaF : AdmissibleGamma F nu psi) (s : ℂ), factor s =
      (xi x : ℂ)⁻¹ * (psi.character (Algebra.trace F E beta) : ℂ) *
        (nu.character (normUnits F E x / u ^ 3) : ℂ)⁻¹ *
        lineEpsilon F nu psi GammaF s ^ 3)

/-- Both the quadratic and the ordinary linearization are realized by
the same c, including the choice zero for a tame character. -/
def Linearizes (psi : LocalAddCharData F) (nu : LocalQuasiCharData F) (c : F) : Prop :=
  let d := nu.conductor - 1
  ((d = 0 ∧ c = 0) ∨ (0 < d ∧ ord F c = ((-(d : ℤ)) : WithTop ℤ))) ∧
  (∀ u : Fˣ, u ∈ unitFiltration F (d / 3 + 1) →
    nu.character u = psi.character (c * ((u : F) - 1 - ((u : F) - 1) ^ 2 / 2))) ∧
  (∀ u : Fˣ, u ∈ unitFiltration F (d / 2 + 1) →
    nu.character u = psi.character (c * ((u : F) - 1)))

/-- The full Weil-side conclusion, including every character twist. -/
def WeilFormulas (m : ℕ) (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (xi : ContinuousQuasiChar E) (beta : E) (a : ResidueField F)
    (V : FDRep ℂ (W F)) : Prop :=
  Module.finrank ℂ V = 3 ∧ smooth F V ∧ Irreducible F V ∧
  (∀ g : W F, determinantCharacter V g =
    xi (Units.map (algebraMap F E).toMonoidHom (recMap F g))) ∧
  artinConductor F V = m + 3 ∧ swan F V = m ∧
  ∀ nu : LocalQuasiCharData F,
    let T := twist V (lift F nu.character)
    let r := S m (nu.conductor - 1)
    smooth F T ∧ Irreducible F T ∧ artinConductor F T = r + 3 ∧ swan F T = r ∧
    ∃ (c : F) (x : Eˣ), Linearizes F psi nu c ∧ (x : E) = beta + algebraMap F E c ∧
      FormulasAt F E m psi hpsi xi beta a nu c x (epsilon F T psi)

variable [IsTopologicalRing F] [IsModuleTopology F E]

private def CentralFormulas (m w : ℕ) (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (xi : ContinuousQuasiChar E) (beta : E) (a : ResidueField F)
    (χ : ContinuousQuasiChar E) (nu : LocalQuasiCharData F) : Prop :=
    letI := residueFieldFintype F
    let d := nu.conductor - 1
    let delta := discriminantDet F E
    let psiE := traceAddCharData F E psi
    ∃ (c : F) (theta : LocalQuasiCharData E) (x : Eˣ),
      Linearizes F psi nu c ∧
      theta.character = χ * (nu.character * delta).compNorm ∧
      theta.conductor = S m d - w + 1 ∧
      (x : E) = beta + algebraMap F E c ∧
      (3 * d < m → ∀ Gamma : AdmissibleGamma E theta psiE,
        (langlandsConstant F E psi : ℂ) * deltaFinite theta psiE Gamma =
          (xi x : ℂ)⁻¹ * (nu.character (normUnits F E x) : ℂ)⁻¹ *
          (psi.character (Algebra.trace F E beta + 3 * c) : ℂ) *
          (if Even m then CubicQuadraticGauss.G (ResidueField F)
            (basePsi F psi hpsi) a else 1)) ∧
      (m < 3 * d → ∃ u : Fˣ, (u : F) = c ∧
        ∀ (Gamma : AdmissibleGamma E theta psiE) (GammaF : AdmissibleGamma F nu psi),
          (langlandsConstant F E psi : ℂ) * deltaFinite theta psiE Gamma =
            (xi x : ℂ)⁻¹ * (psi.character (Algebra.trace F E beta) : ℂ) *
              (nu.character (normUnits F E x / u ^ 3) : ℂ)⁻¹ *
              deltaFinite nu psi GammaF ^ 3)

set_option maxHeartbeats 1000000 in
private theorem assemble (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (m w : ℕ) (hm : w ≤ m)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (hpsiE : (traceAddCharData F E psi).conductor = (w : ℤ) - 1)
    (xi : ContinuousQuasiChar E) (beta : E) (a : ResidueField F)
    (χ : ContinuousQuasiChar E)
    (hbase : ∀ t : Fˣ, χ (Units.map (algebraMap F E).toMonoidHom t) =
      xi (Units.map (algebraMap F E).toMonoidHom t))
    (h : ∀ nu, CentralFormulas F E m w psi hpsi xi beta a χ nu) :
    WeilFormulas F E m psi hpsi xi beta a (sigma F E χ) := by
  have hall : TwistConductors F E m w (χ * (discriminantDet F E).compNorm) := by
    intro nu
    obtain ⟨_, θ, _, _, heq, hcond, _⟩ := h nu
    rw [mul_assoc, ← hcond]
    rw [mul_comm nu.character] at heq
    change IsMultiplicativeConductor E (χ * (discriminantDet F E * nu.character).compNorm)
      θ.conductor
    rw [← heq]
    exact θ.isConductor
  have hi := irreducible_sigma F E hdeg m w χ hall
  obtain ⟨ha, hs⟩ := conductors_sigma F E hdeg hres m w hm psi hpsi hpsiE χ hall
  refine ⟨finrank_sigma F E hdeg χ, smooth_sigma F E χ, hi, fun g =>
    (determinant_sigma F E hdeg χ g).trans (hbase _), ha, hs, ?_⟩
  intro nu
  obtain ⟨hat, hst⟩ := conductors F E hdeg hres m w hm psi hpsi hpsiE χ hall nu
  obtain ⟨c, θ, x, hlin, hθ, hc, hx, hlo, hhi⟩ := h nu
  refine ⟨smooth_twist F _ _ (smooth_sigma F E χ), irreducible_twist F _ _ hi, hat, hst,
    c, x, hlin, hx, ?_, ?_⟩
  · intro hlt s
    obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := E)
      (χ := θ) (ψ := traceAddCharData F E psi)
    have hr : S m (nu.conductor - 1) = m := max_eq_left hlt.le
    rw [epsilon_twist F E hres w (S m (nu.conductor - 1)) (hm.trans (le_max_left _ _)) psi hpsiE χ nu.character
      θ hθ hc Γ, hlo hlt Γ, hr]
  · intro hlt
    obtain ⟨u, hu, hg⟩ := hhi hlt
    refine ⟨u, hu, fun ΓF s => ?_⟩
    obtain ⟨Γ⟩ := AdmissibleGamma.exists_admissible (F := E)
      (χ := θ) (ψ := traceAddCharData F E psi)
    have hr : S m (nu.conductor - 1) = 3 * (nu.conductor - 1) := max_eq_right hlt.le
    have hpos : 0 < nu.conductor - 1 := by omega
    rw [epsilon_twist F E hres w (S m (nu.conductor - 1)) (hm.trans (le_max_left _ _)) psi hpsiE χ nu.character
      θ hθ hc Γ, hg Γ ΓF, hr, lineEpsilon_cube F psi hpsi nu hpos ΓF s, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- Weil-side assertions of thm:sep-deep, including the two explicit
expressions for every twist at every s. -/
theorem deep_weil_formulas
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
    IsMultiplicativeConductor E xi (m - w + 1) ∧
    WeilFormulas F E m psi hpsi xi beta ((commonResidue F E hdeg hres).symm
      (residueMap E (leadingUnit E pi hpi m beta hbeta))) (sigma F E xi) := by
  have h := CubicDeepStationary.exists_deep_central_formulas F E hdeg hres hchar
    m w hw hdeep hprime pi hpi hderiv psi hpsi xi beta hbeta hxi
  refine ⟨(h (trivialQuasiCharData F)).1, assemble F E hdeg hres m w (by omega) psi hpsi
    (CubicTraceImage.traceAddCharData_conductor F E hdeg hres w pi hpi hderiv psi hpsi)
    xi beta _ xi (fun _ => rfl) ?_⟩
  intro nu
  obtain ⟨c, θ, x, hc, hq, hl, hrest⟩ := (h nu).2
  exact ⟨c, θ, x, ⟨hc, hq, hl⟩, hrest⟩

end Common

set_option maxHeartbeats 1500000 in
/-- A single strict correction works for every xi satisfying the
normalized restriction. Its triviality on F gives the uncorrected
central character in the determinant. -/
theorem strict_weil_formulas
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
      StrictCubicKappa.Canonical F E hdeg hres w m psi0 psi hpsi pi hpi a k ∧
      (∀ t : Fˣ, k (Units.map (algebraMap F E).toMonoidHom t) = 1) ∧
      k (normalizedBetaUnit E pi hpi a ha (m : ℤ)) = 1 ∧
      ∀ xi : ContinuousQuasiChar E,
      (∀ u : Eˣ, u ∈ unitFiltration E (jmin m w) →
        (xi * k) u = psiE.character (beta * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) →
      IsMultiplicativeConductor E (xi * k) (m - w + 1) ∧
      WeilFormulas F E m psi hpsi xi beta ((commonResidue F E hdeg hres).symm a)
        (sigma F E (xi * k)) := by
  obtain ⟨k, hk, hkF, hkb, hcalc⟩ :=
    StrictCubicKappa.exists_strict_central_formulas F E hdeg hres hchar w m hmw hm3w
      hprime psi0 psi hpsi pi hpi hderiv a ha hcompat
  refine ⟨k, hk, hkF, hkb, ?_⟩
  intro xi hxi
  obtain ⟨hcond, h⟩ := hcalc xi hxi
  refine ⟨hcond, assemble F E hdeg hres m w (by omega) psi hpsi
    (CubicTraceImage.traceAddCharData_conductor F E hdeg hres w pi hpi hderiv psi hpsi)
    xi _ _ (xi * k) ?_ ?_⟩
  · intro t
    simp only [ContinuousMonoidHom.mul_apply, hkF, mul_one]
  · intro nu
    obtain ⟨c, θ, x, hc, hq, hl, hrest⟩ := h nu
    exact ⟨c, θ, x, ⟨hc, hq, hl⟩, hrest⟩

end
end GL3LLC.CubicWeil
