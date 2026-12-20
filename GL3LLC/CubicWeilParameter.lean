import GL3LLC.LocalWeilSmooth
import GL3LLC.LocalWeilInertia
import GL3LLC.CubicNoNormPullback

/-!
# The corrected cubic Weil parameter

The sign correction cancels the determinant of the action on embeddings.
In degree three, irreducibility follows directly from the conductors of all
twists. An invariant line or quotient line would give a character of W_F
whose restriction is the inducing character. Its inverse would supply a
twist of conductor zero.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.CubicWeil

open LocalWeil MonomialInduction CubicEmbeddingRepresentation CubicInductionConstant
open CubicNoNormPullback FiniteGaloisRepresentations CubicNormalOverfield CategoryTheory
open scoped Classical CubicNormalOverfield

noncomputable section

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem irreducible_twist (V : FDRep ℂ (W F)) (φ : W F →* ℂˣ)
    (h : Irreducible F V) : Irreducible F (twist V φ) := by
  refine ⟨fun U hU => h.1 U ?_, h.2⟩
  intro g v hv
  have h' : (φ g : ℂ) • V.ρ g v ∈ U := hU g v hv
  have hu := U.smul_mem (φ g : ℂ)⁻¹ h'
  have he := inv_smul_smul₀ (φ g).ne_zero (V.ρ g v)
  exact (congrArg (fun z : V => z ∈ U) he).mp hu

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Module.Finite F E] [Algebra.IsSeparable F E]

/-- The determinant-corrected induction, with the rectifier for the
strict range incorporated in the input character. -/
def sigma (χ : ContinuousQuasiChar E) : FDRep ℂ (W F) :=
  twist (induced F E χ) (lift F (discriminantDet F E))

theorem finrank_sigma (hdeg : Module.finrank F E = 3) (χ : ContinuousQuasiChar E) :
    Module.finrank ℂ (sigma F E χ) = 3 :=
  (induced_finrank F E χ).trans hdeg

theorem smooth_sigma (χ : ContinuousQuasiChar E) : smooth F (sigma F E χ) :=
  smooth_twist F _ _ (smooth_induced F E χ)

theorem determinant_sigma (hdeg : Module.finrank F E = 3)
    (χ : ContinuousQuasiChar E) (g : W F) :
    determinantCharacter (sigma F E χ) g =
      χ (Units.map (algebraMap F E).toMonoidHom (recMap F g)) := by
  have hs := permutationSign_sq (W F) (Points F E) g
  rw [sign_eq_lift_det, lift_apply] at hs
  rw [sigma, determinantCharacter_twist, MonoidHom.mul_apply, determinant_induced,
    MonoidHom.pow_apply, induced_finrank, hdeg, lift_apply, pow_succ, hs, one_mul,
    mul_comm (discriminantDet F E (recMap F g)), mul_assoc, ← sq, hs, mul_one]

variable [IsTopologicalRing F] [IsModuleTopology F E]

theorem sigma_twist_iso (χ : ContinuousQuasiChar E) (ν : ContinuousQuasiChar F) :
    Nonempty (twist (sigma F E χ) (lift F ν) ≅
      induced F E (χ * (ν * discriminantDet F E).compNorm)) := by
  rw [sigma, twist_twist, ← lift_mul, mul_comm (discriminantDet F E)]
  exact twist_induced F E χ _

theorem irreducible_induced (hdeg : Module.finrank F E = 3) (χ : ContinuousQuasiChar E)
    (h : ∀ ν : ContinuousQuasiChar F, ν.compNorm ≠ χ) :
    Irreducible F (induced F E χ) := by
  refine ⟨(frame F E).irreducible_of_no_extension (lift E χ)
    (card_embeddings_eq_three F E (overfield F E) hdeg) ?_, ?_⟩
  · intro φ hφ
    obtain ⟨ν, hν⟩ := norm_of_extension F E χ φ hφ
    exact h ν hν
  · rw [induced_finrank, hdeg]
    decide

theorem irreducible_sigma (hdeg : Module.finrank F E = 3) (m w : ℕ)
    (χ : ContinuousQuasiChar E)
    (h : TwistConductors F E m w (χ * (discriminantDet F E).compNorm)) :
    Irreducible F (sigma F E χ) := by
  refine irreducible_twist F _ _ (irreducible_induced F E hdeg χ ?_)
  intro ν hν
  apply not_norm_of_twistConductors F E m w _ h (ν * discriminantDet F E)
  rw [← hν]
  rfl

end
end GL3LLC.CubicWeil
