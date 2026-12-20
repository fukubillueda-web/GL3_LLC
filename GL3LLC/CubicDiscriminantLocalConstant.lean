import GL3LLC.CubicDiscriminantCharacter
import GL3LLC.QuadraticResidueLocalConstant

/-!
# The actual cubic discriminant character's local constant

Both rows of the manuscript's quadratic-character table are now computed
for the actual discriminant norm character and every admissible denominator.
The identification of this rank-one constant with the cubic induction
constant is a separate representation-theoretic obligation.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicDiscriminantLocalConstant

open CubicDiscriminantCharacter ClassicalQuadraticNormCharacter
open QuadraticResidueLocalConstant StationaryLeadingTrace

variable (F E : Type*) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Free F E] [Module.Finite F E]
  [Algebra.IsSeparable F E]

/-- The exact conductor and computational local constant of the actual
cubic discriminant character, with both parity cases constructed. -/
theorem exists_discriminant_local_constant
    (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
    (hchar : residueCharacteristic F = 3)
    (w : ℕ) (pi : ringOfIntegers E)
    (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
    (hderiv : ord E (Polynomial.aeval (pi : E)
      (Polynomial.derivative (minpoly F (pi : E)))) =
      (((w : ℤ) + 2) : WithTop ℤ))
    (r : ResidueField F ≃+* ResidueField E)
    (hr : ∀ z : ResidueField F, r z = extensionResidueMap F E z)
    (psi : LocalAddCharData F) (hpsi : psi.conductor = -1)
    (Psi : FiniteAddChar (ResidueField F)) (hPsi : Psi ≠ 1)
    (hnorm : ∀ z : ResidueField F,
      (psi.character (teichmuller F z : F) : ℂ) = Psi z) :
    letI := residueFieldFintype F
    ∃ delta : LocalQuasiCharData F,
      delta.character = discriminantCharacter F E hchar hres pi hpi ∧
      delta.conductor = (if Even w then 0 else 1) ∧
      ∀ Gamma : AdmissibleGamma F delta psi,
        deltaFinite delta psi Gamma =
          if Even w then finiteQuadraticChar (ResidueField F)
            (-(r.symm (leadingDerivativeResidue F E w pi hpi hderiv)))
          else CubicQuadraticGauss.G (ResidueField F) Psi 1 := by
  letI := residueFieldFintype F
  let chi := discriminantCharacter F E hchar hres pi hpi
  have hchar2 := residue_char_ne_two F hchar
  by_cases hw : Even w
  · obtain ⟨hunit, hpiValue⟩ := discriminantCharacter_even F E hdeg hres hchar
      w hw pi hpi hderiv r hr
    have htriv : QuasiCharTrivialOnUnitFiltration F chi 0 := by
      intro u hu
      let v : unitGroup F := ⟨u, hu⟩
      apply Units.ext
      exact hunit (unitGroupMulEquivRingOfIntegers F v)
    let delta := unramifiedCharData F chi htriv
    refine ⟨delta, rfl, by simp [delta, unramifiedCharData, hw], ?_⟩
    intro Gamma
    rw [if_pos hw, deltaFinite_eq_uniformizer_inv F delta rfl psi hpsi
      (normUniformizerUnit F E pi hpi)
      (CubicNormResidue.norm_uniformizer F E hres (pi : E) hpi)]
    change (chi (normUniformizerUnit F E pi hpi) : ℂ)⁻¹ = _
    rw [show (chi (normUniformizerUnit F E pi hpi) : ℂ) = _ from hpiValue]
    rcases finiteQuadraticChar_isQuadratic (ResidueField F)
        (-(r.symm (leadingDerivativeResidue F E w pi hpi hderiv))) with hz | hz | hz <;>
      simp [hz]
  · have hwOdd : Odd w := Nat.not_even_iff_odd.mp hw
    obtain ⟨hunit, _⟩ := discriminantCharacter_odd F E hdeg hres hchar
      w hwOdd pi hpi hderiv r hr
    have hunit' : ∀ u : unitGroup F,
        (chi (u : Fˣ) : ℂ) =
          finiteQuadraticChar (ResidueField F) (residueUnits F u : ResidueField F) := by
      intro u
      exact hunit (unitGroupMulEquivRingOfIntegers F u)
    let delta := quadraticResidueCharData F hchar2 chi hunit'
    refine ⟨delta, rfl, by simp [delta, quadraticResidueCharData, hw], ?_⟩
    intro Gamma
    rw [if_neg hw]
    exact deltaFinite_eq_G_one F hchar2 delta rfl psi hpsi Psi hPsi hnorm hunit' Gamma

end GL3LLC.CubicDiscriminantLocalConstant
