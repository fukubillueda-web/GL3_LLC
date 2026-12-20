import GL3LLC.BoundaryGaloisFactors
import GL3LLC.WeilRestrictionTwist
import GL3LLC.LocalWeilEpsilon

/-!
# Twisted conductors for restriction and induction

On the restriction of an ambient representation, conjugation is realized
by its ambient action. Equality of the twisted epsilon factors under this
action recovers equality of the Artin conductors. For an induced line,
the corresponding conductor is computed over the inducing field.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory MonomialInduction FiniteGaloisRepresentations ArtinTraceCharacter
open BoundaryCharacterAction

variable (F T M : Type) [Field F] [Field T] [Field M]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]

private theorem artin_eq (φ : LocalAddCharData T) (V U : FDRep ℂ (W T))
    (hd : Module.finrank ℂ V = Module.finrank ℂ U)
    (he : ∀ z, epsilon T V φ z = epsilon T U φ z) :
    artinConductor T V = artinConductor T U := by
  have h := EpsilonPower.exponent_recovery T
    (m := (artinConductor T V : ℤ) + (Module.finrank ℂ V : ℤ) * φ.conductor)
    (n := (artinConductor T U : ℤ) + (Module.finrank ℂ U : ℤ) * φ.conductor)
    (b := (central T U φ : ℂ)) (central T V φ).ne_zero he
  rw [hd] at h
  exact_mod_cast add_right_cancel h

section Restriction

variable [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]

private theorem conjugate_restriction_twist (R : FDRep ℂ (W F)) (t : W F)
    (μ : W T →* ℂˣ) :
    Nonempty (twist (restrict F T R) μ ≅
      twist (resRep (conjugation F T t).toMonoidHom (restrict F T R)) μ) := by
  let e : R ≃ₗ[ℂ] R := LinearEquiv.ofLinear (R.ρ t) (R.ρ t⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
  refine ⟨Action.mkIso e.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change (R.ρ t).comp ((μ g : ℂ) • R.ρ (inclusion F T g)) =
    ((μ g : ℂ) • R.ρ (inclusion F T (conjugation F T t g))).comp (R.ρ t)
  ext v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    LinearMap.smul_apply, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
    ← map_mul, inclusion_conjugation, inv_mul_cancel_right]

/-- Pulling a character back by a Galois automorphism does not change
the twisted Artin conductor of a restricted representation. -/
theorem twist_artin_pull (ψ : LocalAddCharData F) (R : FDRep ℂ (W F)) (hs : smooth F R)
    (τ : FDRep ℂ (W T)) (i : restrict F T R ≅ τ)
    (g : T ≃ₐ[F] T) (η : ContinuousQuasiChar T) :
    artinConductor T (twist τ (lift T (pull g η))) =
      artinConductor T (twist τ (lift T η)) := by
  obtain ⟨t, rfl⟩ := projection_surjective F T (galoisEmbedding F T) g
  let μ := pull (projection F T (galoisEmbedding F T) t) η
  have hr := smooth_restrict F T R hs
  have hτ := smooth_restrict_iso F T R τ i hs
  obtain ⟨j⟩ := conjugate_restriction_twist F T R t (lift T μ)
  apply artin_eq T (traceAddCharData F T ψ) (twist τ (lift T μ)) (twist τ (lift T η)) rfl
  intro z
  have hi (ν : ContinuousQuasiChar T) := epsilon_iso T _ _ (smooth_twist T _ ν hr)
    (smooth_twist T _ ν hτ) (twistRestrictIso F T R τ i _) (traceAddCharData F T ψ) z
  rw [← hi μ, ← hi η, epsilon_iso T _ _ (smooth_twist T _ μ hr)
    (smooth_twist T _ μ (smooth_conjugate F T _ hr t)) j]
  exact BoundaryGaloisFactors.epsilon_pull F T ψ _ hr t η z

end Restriction

variable [Algebra T M] [ValuativeExtension T M] [Module.Finite T M] [Algebra.IsSeparable T M]

/-- Compute the twisted Artin conductor using the character over the inducing field. -/
theorem twist_artin_induced (hres : residueDegree T M = 1) (φ : LocalAddCharData T)
    (ξ : ContinuousQuasiChar M) (η : ContinuousQuasiChar T) :
    (artinConductor T (twist (induced T M ξ) (lift T η)) : ℤ) +
      (Module.finrank T M : ℤ) * φ.conductor =
        ((canonicalLocalQuasiCharData M (ξ * η.compNorm)).conductor : ℤ) +
          (traceAddCharData T M φ).conductor := by
  obtain ⟨i⟩ := twist_induced T M ξ η
  have he := epsilon_iso T _ _ (smooth_twist T _ _ (smooth_induced T M ξ))
    (smooth_induced T M _) i φ
  rw [artin_eq T φ _ _ (FDRep.isoToLinearEquiv i).finrank_eq he]
  exact artin_induced_of_residueDegree_one T M hres φ
    (canonicalLocalQuasiCharData M (ξ * η.compNorm))

end GL3LLC.LocalWeil
