import GL3LLC.BoundaryCompositumAction
import GL3LLC.BoundaryCharacterAction
import GL3LLC.BoundaryTraceNormalization
import GL3LLC.WeilProjectiveRigidity
import GL3LLC.WeilConjugateInduction

/-!
# Galois invariance of the character-twisted local factors

The normalized trace character is itself a trace pullback from a
dilated character of the ground field. This allows us to use the
induction identities before changing the additive character back.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryGaloisFactors

open BoundaryCompositum BoundaryTraceNormalization BoundaryCharacterAction
open LocalWeil CubicComparison ArtinTraceCharacter FiniteGaloisRepresentations
open CubicInductionConstant CategoryTheory
open scoped Classical

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [IsGalois F T]
  (ψ : LocalAddCharData F) (φ : LocalAddCharData T)
  (hsc : ∀ x : T, φ.character x =
    (traceAddCharData F T ψ).character ((ramificationIndex F T:T)⁻¹*x))

private theorem local_add_ext (φ₁ φ₂ : LocalAddCharData T)
    (he : ∀ x, φ₁.character x = φ₂.character x) : φ₁ = φ₂ := by
  cases φ₁ with | mk χ n hn =>
    cases φ₂ with | mk ψ' m hm =>
      have heq : χ = ψ' := ContinuousAddChar.ext he
      subst ψ'
      have := hn.unique hm
      subst m
      rfl

include hsc in
theorem normalized_as_trace [CharP (ResidueField F) 3] (ht : ¬3 ∣ Module.finrank F T) :
    φ = traceAddCharData F T (divideByUnit F ψ (ramificationIndex F T:F) (ord_index F T ht)) := by
  apply local_add_ext
  intro x
  rw [hsc, traceAddCharData_apply, traceAddCharData_apply, divideByUnit_apply,
    ← map_natCast (algebraMap F T), ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul]

local notation "pr" => projection F T (galoisEmbedding F T)
local notation "ψT" => traceAddCharData F T ψ

theorem lift_pull (ν : ContinuousQuasiChar T) (t : W F) :
    lift T (pull (pr t) ν) = (lift T ν).comp (conjugation F T t).toMonoidHom := by
  ext x : 1
  exact (conjugation_lift F T t ν x).symm

theorem line_pull (g : T ≃ₐ[F] T) (ν : LocalQuasiCharData T)
    (Γν : AdmissibleGamma T ν ψT)
    (Γμ : AdmissibleGamma T (data g ν) ψT) (s : ℂ) :
    lineEpsilon T (data g ν) ψT Γμ s = lineEpsilon T ν ψT Γν s := by
  obtain ⟨t,rfl⟩ := projection_surjective F T (galoisEmbedding F T) g
  apply lineEpsilon_conjugate F T ν _ t _ ψ Γν Γμ s
  exact fun x => DFunLike.congr_fun (lift_pull F T ν.character t) x

variable (τ : FDRep ℂ (W T)) (hτ : smooth T τ) (t : W F)

include hτ in
theorem epsilon_pull (ν : ContinuousQuasiChar T) (s : ℂ) :
    epsilon T (MonomialInduction.twist (resRep (conjugation F T t).toMonoidHom τ)
      (lift T (pull (pr t) ν))) ψT s =
      epsilon T (MonomialInduction.twist τ (lift T ν)) ψT s := by
  rw [lift_pull]
  exact epsilon_conjugate F T _ (smooth_twist T τ ν hτ) t ψ s

theorem det_conjugate (ω : W F →* ℂˣ)
    (hdet : determinantCharacter τ = ω.comp (LocalWeil.inclusion F T)) :
    determinantCharacter (resRep (conjugation F T t).toMonoidHom τ) =
      determinantCharacter τ := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  change (determinantCharacter τ (conjugation F T t x) : ℂ) = (determinantCharacter τ x : ℂ)
  rw [hdet, MonoidHom.comp_apply, MonoidHom.comp_apply, inclusion_conjugation,
    map_mul, map_mul, map_inv, mul_comm (ω t), mul_inv_cancel_right]

variable {E V : Type} [Field E] [TopologicalSpace E] [Algebra T E]
  [AddCommGroup V] [Module ℂ V] (m : ℕ) (ξ : ContinuousQuasiChar E)
  (π : Representation ℂ (GodementJacquet.Group3 T) V)
  (hM : Matches T E φ m ξ π τ)
  (hπ : ∀ (g : T ≃ₐ[F] T) (ν : ContinuousQuasiChar T) (s : ℂ),
    GodementJacquet.epsilon T (GodementJacquet.twist T π (pull g ν)) φ s =
    GodementJacquet.epsilon T (GodementJacquet.twist T π ν) φ s)

omit [IsGalois F T] in
include hπ hM in
theorem weil_pull (g : T ≃ₐ[F] T) (ν : ContinuousQuasiChar T) (s : ℂ) :
    epsilon T (MonomialInduction.twist τ (lift T (pull g ν))) φ s =
    epsilon T (MonomialInduction.twist τ (lift T ν)) φ s := by
  rw [epsilon_all T φ m ξ π τ hM, epsilon_all T φ m ξ π τ hM, hπ]

omit [IsGalois F T] in
include hπ hM in
theorem stable_selfTwists (hφ : φ.conductor = -1)
    (hx : selfTwists T τ = AutomorphicSelfTwist.X T π)
    (g : T ≃ₐ[F] T) (η : ContinuousQuasiChar T) (hη : η ∈ selfTwists T τ) :
    pull g η ∈ selfTwists T τ := by
  have hc : pull g η ^ 3 = 1 := by rw [← map_pow, selfTwist_cube T τ hM.1 η hη, map_one]
  rw [hx]
  apply GodementJacquet.converse_twist T π hM.2.2.2.2.2.2.1 φ hφ
    (ξ.toMonoidHom.comp (Units.map (algebraMap T E).toMonoidHom))
    hM.2.2.2.2.2.2.2.2.2.1 _ hc
  intro ν s
  obtain ⟨μ,rfl⟩ := (pull g).surjective ν
  rw [← map_mul, hπ, hπ, ← epsilon_all T φ m ξ π τ hM, ← epsilon_all T φ m ξ π τ hM]
  exact epsilon_selfTwist T τ hM.2.1 η hη μ φ s

include hπ hM hsc in
theorem conjugate_factors [CharP (ResidueField F) 3] (ht : ¬3 ∣ Module.finrank F T)
    (ν : ContinuousQuasiChar T) (s : ℂ) :
    epsilon T (MonomialInduction.twist (resRep (conjugation F T t).toMonoidHom τ)
      (lift T ν)) φ s = epsilon T (MonomialInduction.twist τ (lift T ν)) φ s := by
  obtain ⟨μ,rfl⟩ := (pull (pr t)).surjective ν
  rw [weil_pull F T φ τ m ξ π hM hπ, normalized_as_trace F T ψ φ hsc ht]
  exact epsilon_pull F T _ τ hM.2.1 t μ s

end GL3LLC.BoundaryGaloisFactors
