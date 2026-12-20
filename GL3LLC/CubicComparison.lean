import GL3LLC.AutomorphicCubicFactors
import GL3LLC.LocalWeilWild
import GL3LLC.CubicWildDifferent

/-!
# Determinant and epsilon comparison for adapted cubic data

The Weil calculation provides a simultaneous linearizer. The ordinary
linearization is sufficient on the matrix side. Both calculations use
the very same unit beta+c and agree for all complex s.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicComparison

open AutomorphicCubic
open CubicWeil LocalWeil CubicInductionConstant CubicTwistResidue CubicResidueData
open ResidualCharThree ManuscriptCorrectionCharacter StationaryActualBetaOrder ArtinTraceCharacter

noncomputable section

open GodementJacquet CubicIwahoriBasis Section17IwahoriPowers IwahoriUnits IwahoriPlane
open IwahoriDeterminantPhase CubicStationaryArithmetic Section17Supercuspidal
open Section17ClassicalDepth CompactInducedLine

section Common

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))

variable (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (hm : 0 < m) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Group3 F) V) (hind : IsInduced I χ ρ) (hρ : IsSupercuspidal ρ)
  (ν : LocalQuasiCharData F) (c : F) (hc : TwistCoefficient F ψ ν c)
  (x : Eˣ) (hx : (x : E) = β + algebraMap F E c)
  (hchar : residueCharacteristic F = 3) (hp : ¬ 3 ∣ m)

open EpsilonPower

omit [ValuativeRel E] [IsNonarchimedeanLocalField E] [ValuativeExtension F E]
  [Module.Finite F E] in
include hp in
theorem formulas_unique (a : ResidueField F) (f g : ℂ → ℂ)
    (hf : FormulasAt F E m ψ hψ ξ β a ν c x f)
    (hg : FormulasAt F E m ψ hψ ξ β a ν c x g) : ∀ s, f s = g s := by
  have hne : m ≠ 3 * (ν.conductor - 1) := fun h => hp ⟨_, h⟩
  intro s
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨u, hu, hfu⟩ := hf.2 hlt
    obtain ⟨v, hv, hgv⟩ := hg.2 hlt
    have he : u = v := Units.ext (hu.trans hv.symm)
    subst v
    obtain ⟨Γ⟩ : Nonempty (AdmissibleGamma F ν ψ) := AdmissibleGamma.exists_admissible
    exact (hfu Γ s).trans (hgv Γ s).symm
  · exact (hf.1 hlt s).trans (hg.1 hlt s).symm

/-- The central action is stated on the scalar matrix for every t ∈ Fˣ.
The last clause records the entire twisted conductor and epsilon comparison. -/
def Matches (W₀ : FDRep ℂ (W F)) : Prop :=
  Module.finrank ℂ W₀ = 3 ∧ smooth F W₀ ∧ Irreducible F W₀ ∧
  irreducibleOnWildInertia F W₀ ∧ artinConductor F W₀ = m + 3 ∧ swan F W₀ = m ∧
  IsSupercuspidal ρ ∧ swanConductor F ρ = m ∧
  (∀ g : W F, determinantCharacter W₀ g =
    ξ (Units.map (algebraMap F E).toMonoidHom (recMap F g))) ∧
  (∀ (t : Fˣ) (v : V), ρ (Units.map (algebraMap F (Mat F)).toMonoidHom t) v =
    (ξ (Units.map (algebraMap F E).toMonoidHom t) : ℂ) • v) ∧
  ∀ ν : LocalQuasiCharData F,
    let T := MonomialInduction.twist W₀ (lift F ν.character)
    let P := GodementJacquet.twist F ρ ν.character
    let r := S m (ν.conductor - 1)
    smooth F T ∧ Irreducible F T ∧ irreducibleOnWildInertia F T ∧
    artinConductor F T = r + 3 ∧ swan F T = r ∧ swanConductor F P = r ∧
    ∀ s : ℂ, LocalWeil.epsilon F T ψ s = GodementJacquet.epsilon F P ψ s

include hm hβ htype hψ hind hρ hchar hp in
theorem of_weil_formulas (W₀ : FDRep ℂ (W F))
    (hw : WeilFormulas F E m ψ hψ ξ β ((commonResidue F E hdeg hres).symm
      (residueMap E (leadingUnit E pi hpi m β hβ))) W₀) :
    Matches F E ψ m ξ ρ W₀ := by
  obtain ⟨hwild, htwild⟩ := WeilFormulas.wild F E m ψ hψ ξ β _ W₀ hw hchar hp
  obtain ⟨hd, hs, hi, hdet, ha, hsw, ht⟩ := hw
  have hcond := model_swan F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ hchar hp
  refine ⟨hd, hs, hi, hwild, ha, hsw, hρ, hcond, hdet, ?_, ?_⟩
  · intro t v
    have he : Units.map (algebraMap F (Mat F)).toMonoidHom t =
        embUnit F E hdeg hres pi hpi (Units.map (algebraMap F E).toMonoidHom t) := by
      apply Units.ext
      rw [embUnit_val]
      exact (AlgHom.commutes (emb F E hdeg hres pi hpi) (t : F)).symm
    rw [he]
    exact central_character F E hdeg hres pi hpi ψ m β ξ I χ htype ρ hind t v
  · intro ν
    obtain ⟨hs', hi', ha', hsw', c, x, hc, hx, hwf⟩ := ht ν
    have hlin := of_linearizes F ψ ν c hc
    obtain ⟨hps, hpf⟩ := automorphic_factors F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ρ hind hρ ν c hlin x hx hchar hp
    exact ⟨hs', hi', htwild _, ha', hsw', hps,
      formulas_unique F E ψ hψ m β ξ ν c x hp _ _ _ hwf hpf⟩

variable [Algebra.IsSeparable F E] [IsTopologicalRing F] [IsModuleTopology F E]

include hchar hβ htype hψ hind hp in
/-- Theorem thm:sep-deep for the adapted character model. -/
theorem deep (w : ℕ) (hdeep : 3*w < m)
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) = (((w : ℤ) + 2) : WithTop ℤ))
    (hξ : ∀ u : Eˣ, u ∈ unitFiltration E ((m + 1 - w) / 2) →
      ξ u = (traceAddCharData F E ψ).character
        (β * ((u : E) - 1 - ((u : E) - 1) ^ 2 / 2))) :
    IsMultiplicativeConductor E ξ (m - w + 1) ∧
    Matches F E ψ m ξ ρ (sigma F E ξ) := by
  have hρ := adapted_supercuspidal F E hdeg hres pi hpi m (by omega) hp ψ hψ hchar β hβ ξ I χ htype ρ hind
  have hw := CubicWildDifferent.w_pos F E hdeg hres hchar w pi hpi hderiv
  obtain ⟨hc, hwf⟩ := deep_weil_formulas F E hdeg hres hchar m w hw hdeep hp pi hpi hderiv
    ψ hψ ξ β hβ hξ
  exact ⟨hc, of_weil_formulas F E hdeg hres pi hpi ψ hψ m (by omega) β hβ ξ I χ htype
    ρ hind hρ hchar hp _ hwf⟩

end Common

set_option maxHeartbeats 1200000 in
/-- The strict comparison after normalization, with the character k
chosen independently of xi and of the determinant twist. -/
theorem strict_normalized
    (F E : Type) [Field F] [Field E] [CharZero F] [CharZero E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] [Module.Free F E]
    [Module.Finite F E] [Algebra.IsSeparable F E]
    [IsTopologicalRing F] [IsModuleTopology F E]
    [CharP (ResidueField E) 3] [Fintype (ResidueField E)]
    {V : Type} [AddCommGroup V] [Module ℂ V]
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
      ∀ (I : Subgroup (Group3 F)) (χ : I →* ℂˣ),
        Adapted F E hdeg hres pi hpi psi m beta xi I χ →
        ∀ ρ : Representation ℂ (Group3 F) V, IsInduced I χ ρ →
          Matches F E psi m xi ρ (sigma F E (xi * k)) := by
  obtain ⟨k, hk, hkF, hkb, hcalc⟩ := strict_weil_formulas F E hdeg hres hchar w m hmw hm3w
    hprime psi0 psi hpsi pi hpi hderiv a ha hcompat
  refine ⟨k, hk, hkF, hkb, ?_⟩
  intro xi hxi
  obtain ⟨hcond, hwf⟩ := hcalc xi hxi
  refine ⟨hcond, ?_⟩
  intro I χ htype ρ hind
  let beta : E := (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ))
  have hbeta := teichmuller_uniformizer_zpow_order E m pi hpi a ha
  have hρ := adapted_supercuspidal F E hdeg hres pi hpi m (by omega) hprime psi hpsi hchar beta
    hbeta xi I χ htype ρ hind
  have hlead : leadingUnit E pi hpi m beta hbeta = teichmuller E a := by
    apply Subtype.ext
    change (teichmuller E a : E) * (pi : E) ^ (-(m : ℤ)) * (pi : E) ^ m = _
    rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hpi.ne_zero), mul_one]
  refine of_weil_formulas F E hdeg hres pi hpi psi hpsi m (by omega) beta hbeta xi I χ htype
    ρ hind hρ hchar hprime _ ?_
  simpa only [hlead, residueMap_teichmuller] using hwf

end
end GL3LLC.CubicComparison
