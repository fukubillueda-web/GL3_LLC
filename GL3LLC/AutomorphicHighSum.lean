import GL3LLC.AutomorphicCharacterModel
import GL3LLC.AutomorphicScalarLinear

/-!
# The adapted character in the high even sum

At depth 3a the inducing character is already linear. Its value cancels
the non-scalar part of the Fourier phase on the entire group at this depth.
Summing the remaining determinant and trace factors over the diagonal
representatives gives the rank-one cube in thm:general-automorphic-factors.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.AutomorphicCubic

open GodementJacquet CubicIwahoriBasis IwahoriUnits IwahoriDeterminantPhase

variable (F E : Type) [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [Module.Finite F E]
  (hdeg : Module.finrank F E = 3) (hres : residueDegree F E = 1)
  (pi : ringOfIntegers E) (hpi : (ValuativeRel.valuation E).IsUniformizer (pi : E))
  (ψ : LocalAddCharData F) (hψ : ψ.conductor = -1)
  (m : ℕ) (hm : 0 < m) (β : E) (hβ : ord E β = ((-(m : ℤ)) : WithTop ℤ))
  (ξ : ContinuousQuasiChar E) (I : Subgroup (Group3 F)) (χ : I →* ℂˣ)
  (htype : Adapted F E hdeg hres pi hpi ψ m β ξ I χ)
  (ν : LocalQuasiCharData F) (c : F) (hc : TwistCoefficient F ψ ν c)
  (x : Eˣ) (hx : (x : E) = β + algebraMap F E c)
  (hchar : residueCharacteristic F = 3) (a : ℕ) (ha : 0 < a)
  (hd : ν.conductor - 1 = 2 * a) (hlt : m < 3 * (ν.conductor - 1))

include hψ hm hβ htype hchar ha hd hlt

theorem high_le : U F (3 * (a : ℤ)) (by omega) ≤ I := by
  obtain ⟨hU, _⟩ := deep_character F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
  exact (U_antitone F _ _ (by omega)).trans hU

include hx in
theorem high_phase (g : Group3 F) (hg : g ∈ U F (3 * (a : ℤ)) (by omega)) :
    (ψ.character ((embUnit F E hdeg hres pi hpi x).val * (g.val - 1)).trace : ℂ) *
      coefficient F I χ ν g⁻¹ =
    (ν.character (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ *
      (ψ.character (c * (g.val - 1).trace) : ℂ) := by
  obtain ⟨hU, hlin⟩ := deep_character F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype hchar
  have hg' : g ∈ U F ((m / 2 + 1 : ℕ) : ℤ) (by omega) := U_antitone F _ _ (by omega) hg
  rw [coefficient_inv F I χ ν g (hU hg'), hlin g hg',
    trace_shift_mul F E hdeg hres pi hpi β c x hx, ContinuousAddChar.map_add_eq_mul,
    Units.val_mul, mul_comm (_ : ℂ) (ψ.character (c * (g.val - 1).trace) : ℂ),
    mul_assoc, ← mul_assoc (_ : ℂ) (_ : ℂ) (ν.character _ : ℂ)⁻¹,
    mul_inv_cancel₀ (Units.ne_zero _), one_mul, mul_comm]

include hc hx in
theorem high_sum (u : Fˣ) (hu : (u : F) = c) (rho : ringOfIntegers F)
    (hrho : (ValuativeRel.valuation F).IsUniformizer (rho : F))
    (Γ : AdmissibleGamma F ν ψ) :
    letI := residueFieldFintype F
    let b := embUnit F E hdeg hres pi hpi x
    let y := AutomorphicScalarSum.R F rho hrho a ha
    (ν.character u : ℂ)⁻¹ ^ 3 * (ψ.character (u : F) : ℂ) ^ 3 *
      ((Real.sqrt (residueCard F : ℝ) : ℂ)⁻¹ ^ 3 *
        (∑ z, (ψ.character (b.val * ((y z).val - 1)).trace : ℂ) *
          coefficient F I χ ν (y z)⁻¹)) = deltaFinite ν ψ Γ ^ 3 := by
  letI := residueFieldFintype F
  subst c
  have hval := (hc.1.resolve_left (fun h => by omega)).2
  refine Eq.trans ?_ (AutomorphicScalarSum.linear_cube F rho hrho a ha ψ ν u hψ hd hval hc.2 Γ)
  congr 2
  refine Finset.sum_congr rfl fun z _ => ?_
  exact high_phase F E hdeg hres pi hpi ψ hψ m hm β hβ ξ I χ htype ν (u : F) x hx
    hchar a ha hd hlt _ (AutomorphicScalarSum.R_mem F rho hrho a ha z)

end GL3LLC.AutomorphicCubic
