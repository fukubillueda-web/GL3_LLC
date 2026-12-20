import GL3LLC.BoundaryGaloisFactors
import GL3LLC.BoundaryAutomorphicInvariant
import GL3LLC.BoundaryProjectiveTwist

/-!
# Invariance of the boundary parameter over the tame field

The norm character is invariant at every shifted generator. The
explicit local formulas then give invariance of the twisted factors.
These identities first identify the stable subgroup and then remove
the scalar twist in the conjugate representation.
-/

open LanglandsFirstMainLemma Polynomial
namespace GL3LLC

open ArtinTraceCharacter BoundaryCompositum BoundaryTraceNormalization
open BoundaryGaloisFactors BoundaryCharacterAction CubicInductionConstant
open FiniteGaloisRepresentations DeterminantDescent CategoryTheory
open CubicComparison LocalWeil GodementJacquet BoundaryOcticPlane
open BoundaryTameSplittingCompletion2 BoundaryPrimedQuartic
open scoped Classical

namespace CubicParameter

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} (A : CubicParameter F m)
  (T K : Type) [Field T] [Field K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra F T] [Algebra F K] [Algebra A.E K] [Algebra T K]
  [ValuativeExtension A.E K] [IsScalarTower F A.E K] [IsScalarTower F T K]
  [Module.Finite F T] [Module.Finite A.E K]
  (ht : ¬ 3 ∣ Module.finrank F T) (hK : Module.finrank A.E K = Module.finrank F T)
  (ξ : ContinuousQuasiChar A.E)

include ht hK in
theorem shifted_pullback (n : ℕ) (g : T ≃ₐ[F] T) (x y : Kˣ) (c : T)
    (hx : (x:K) = algebraMap T K (n:T) * algebraMap A.E K A.β + algebraMap T K c)
    (hy : (y:K) = algebraMap T K (n:T) * algebraMap A.E K A.β + algebraMap T K (g.symm c)) :
    ξ.compNorm y = ξ.compNorm x := by
  obtain ⟨σ,hσ⟩ := exists_lift_of_cubic F A.E T K A.degree ht hK g.symm
  have he : y = Units.map σ.toAlgHom.toMonoidHom x := by
    apply Units.ext
    change (y:K) = σ (x:K)
    rw [hx, hy, map_add, map_mul, hσ, hσ, map_natCast, AlgEquiv.commutes]
    simp
  rw [he]
  exact compNorm_invariant A.E K ξ σ x

end CubicParameter

namespace BoundaryTameBase


variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]
  [CharP (ResidueField F) 3] [CharP (ResidueField T) 3]
  (ht : ¬ 3 ∣ Module.finrank F T)
  (m : ℕ) (hp : ¬ 3 ∣ m) (N s : F)
  (hN : ord F N = ((-(m:ℤ):ℤ):WithTop ℤ))
  (hs : s = 0 ∨ ∃ h : ℕ, m = 2*h ∧ ord F s = ((-(h:ℤ):ℤ):WithTop ℤ))
  [IsSplittingField F T (integralBoundaryOctic s N)]
  (b : ℕ) (hb : ramificationIndex F T * m = 4*b)
  (ϖ : ringOfIntegers T) (hϖ : (ValuativeRel.valuation T).IsUniformizer (ϖ:T))
  (u : ringOfIntegers T)
  (φ : LocalAddCharData T) (hφ : φ.conductor = -1)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Group3 T) V)
  (B : CubicParameter T (4*b))
  (ξ : ContinuousQuasiChar B.E) (hmodel : B.Model φ ρ ξ)
  (hA : B.Depressed ((u:T)^3 * algebraMap F T N) ((u:T)^2 * algebraMap F T s))



variable (ψ : LocalAddCharData F)
  (hsc : ∀ x : T, φ.character x =
    (traceAddCharData F T ψ).character ((ramificationIndex F T:T)⁻¹*x))
  (hu : (u:T) = (ramificationIndex F T:T))
  (hξ : ∀ (g : T ≃ₐ[F] T) (x y : B.Eˣ) (c : T),
    (x:B.E) = B.β + algebraMap T B.E c →
    (y:B.E) = B.β + algebraMap T B.E (g.symm c) → ξ y = ξ x)
  (τ : FDRep ℂ (W T)) (hM : Matches T B.E φ (4*b) ξ ρ τ)
  (hn : Nat.card (SelfTwist.X τ) = 9)
  (hx : selfTwists T τ = AutomorphicSelfTwist.X T ρ)
  (hdigits : BoundaryTwistDigits.Realizes T b φ ϖ (selfTwists T τ)
    (scaledS F T m N s hN hs ((ϖ:T)^b) (BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ))
    (scaledB F T m N s hN hs ((ϖ:T)^b) (BoundaryPrimedQuartic.scale_order F T m b hb ϖ hϖ)))
  (ω : W F →* ℂˣ)
  (hdet : determinantCharacter τ = ω.comp (LocalWeil.inclusion F T))

omit [IsSplittingField F T (integralBoundaryOctic s N)] in
include ht hp hb hφ hmodel hA hsc hu hξ in
theorem automorphic_invariant :
    ∀ (g : T ≃ₐ[F] T) (ν : ContinuousQuasiChar T) (z : ℂ),
    GodementJacquet.epsilon T (GodementJacquet.twist T ρ (pull g ν)) φ z =
    GodementJacquet.epsilon T (GodementJacquet.twist T ρ ν) φ z := by
  have hp' : ¬ 3 ∣ 4*b := hb ▸ CubicParameter.pullback_prime T ht hp
  intro g
  apply BoundaryAutomorphicInvariant.epsilon_pull F T B hp' φ hφ ρ ξ hmodel _ _ hA g
    (by simp [hu]) (by simp [hu]) (normalized_trace_invariant F T ψ φ hsc g) (hξ g)
  rw [normalized_as_trace F T ψ φ hsc ht]
  exact line_pull F T _ g

include ht hp hφ hmodel hA hsc hu hξ hM hn hx hdigits hdet in
set_option maxHeartbeats 1700000 in
theorem linear_invariance :
    (∀ g : T ≃ₐ[F] T, ∀ η ∈ selfTwists T τ, pull g η ∈ selfTwists T τ) ∧
    Invariant (LocalWeil.inclusion F T) τ := by
  have hp' : ¬ 3 ∣ 4*b := hb ▸ CubicParameter.pullback_prime T ht hp
  have hb₀ : 0 < b := by omega
  have hπ := automorphic_invariant F T ht m hp N s b hb u φ hφ ρ B ξ hmodel hA ψ hsc hu hξ
  have hst := stable_selfTwists F T φ τ (4*b) ξ ρ hM hπ hφ hx
  refine ⟨hst, invariant_of_conjugation F T τ (fun t => ?_)⟩
  exact projective_rigidity T φ hφ (4*b) ξ ρ τ hM hx _
    (smooth_conjugate F T τ hM.2.1 t) (det_conjugate F T τ t ω hdet)
    (conjugate_factors F T ψ φ hsc τ t (4*b) ξ ρ hM hπ ht)
    (BoundaryProjectiveTwist.exists_twist F T m N s hN hs b hb hb₀ ϖ hϖ φ hφ τ
      hM.2.1 hM.2.2.1 hM.1 hn hdigits (normalized_trace_invariant F T ψ φ hsc) hst t)

end BoundaryTameBase
end GL3LLC
