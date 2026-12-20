import GL3LLC.DeligneHenniartWeil
import GL3LLC.FourierDegreeOne

/-!
# Weil factors under degree-one extension

There is one embedding, so restriction has the same invariant subspaces
and the projection formula identifies induction of a restriction with
the original representation. The trivial line fixes the induction constant.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.LocalWeil

open CategoryTheory CubicEmbeddingRepresentation CubicNormalOverfield
  ArtinTraceCharacter CubicInductionConstant FiniteGaloisRepresentations
open scoped Classical CubicNormalOverfield

variable (F T : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T]
  [Module.Finite F T] [Algebra.IsSeparable F T] (h : Module.finrank F T = 1)

include h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeExtension F T] in
private theorem points_unique : Nonempty (Unique (Points F T)) :=
  Fintype.card_eq_one_iff_nonempty_unique.mp
    ((card_embeddings_eq_finrank F T (overfield F T)).trans h)

theorem inclusion_surjective_one : Function.Surjective (inclusion F T) := by
  obtain ⟨u⟩ := points_unique F T h
  letI : Unique (Points F T) := u
  intro g
  exact (stabilizer_base F T g).mp (Subsingleton.elim _ _)

theorem irreducible_restrict_one (V : FDRep ℂ (W F)) (hi : Irreducible F V) :
    Irreducible T (restrict F T V) := by
  refine ⟨fun U hu => hi.1 U ?_, hi.2⟩
  intro g v hv
  obtain ⟨t,rfl⟩ := inclusion_surjective_one F T h g
  exact hu t v hv

omit [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [ValuativeExtension F T] in
/-- Evaluation on the unique embedding identifies the permutation tensor with V. -/
theorem permutationTensor_one (V : FDRep ℂ (W F)) :
    Nonempty (permutationTensor F T V ≅ V) := by
  obtain ⟨u⟩ := points_unique F T h
  letI : Unique (Points F T) := u
  let e := LinearEquiv.funUnique (Points F T) ℂ V
  refine ⟨Action.mkIso e.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change e.toLinearMap.comp ((permutationTensor F T V).ρ g) = (V.ρ g).comp e.toLinearMap
  apply LinearMap.ext
  intro v
  change V.ρ g (v (g⁻¹ • (default : Points F T))) = V.ρ g (v default)
  rw [Subsingleton.elim (g⁻¹ • (default : Points F T)) default]

theorem langlandsConstant_one_extension (ψ : LocalAddCharData F) :
    langlandsConstant F T ψ = 1 := by
  obtain ⟨i⟩ := Fourier.degree_one_induction F T h 1
  have he := epsilon_iso F _ _ (smooth_induced F T 1)
    (Fourier.smooth_line F (trivialQuasiCharData F)) i ψ (1/2)
  rw [epsilon_half,central_induced_one,epsilon_half] at he
  apply Units.ext
  exact he.trans (congrArg Units.val ((central_finite F (overfield F T) (closureMap F T)
    (lineRep 1) ψ).trans (ArtinRankOne.rootNumber_line_one F _ ψ)))

theorem epsilon_restrict_one (ψ : LocalAddCharData F) (V : FDRep ℂ (W F))
    (hV : smooth F V) (s : ℂ) :
    epsilon T (restrict F T V) (traceAddCharData F T ψ) s = epsilon F V ψ s := by
  obtain ⟨i⟩ := projection_formula F T V
  obtain ⟨j⟩ := permutationTensor_one F T h V
  have hu := smooth_restrict F T V hV
  have he := epsilon_iso F _ _ (smooth_vectorInduced F T _ hu) hV (i ≪≫ j) ψ s
  rwa [epsilon_vector_induced F T ψ _ hu, langlandsConstant_one_extension F T h ψ,
    Units.val_one, one_pow, one_mul] at he

local instance (R : Type) [Field R] [ValuativeRel R] : ValuativeExtension R R :=
  ⟨fun _ _ => Iff.rfl⟩

omit h in
private theorem induced_self_epsilon (ψ : LocalAddCharData F) (ν : LocalQuasiCharData F)
    (Γ : AdmissibleGamma F ν ψ) (s : ℂ) :
    epsilon F (induced F F ν.character) ψ s = lineEpsilon F ν ψ Γ s := by
  have ht : traceAddCharData F F ψ = ψ := by
    apply LocalAddCharData.eq_of_character_eq
    ext x : 1
    rw [traceAddCharData_apply, Algebra.trace_self_apply]
  have he (φ : LocalAddCharData F) (hφ : traceAddCharData F F ψ = φ)
      (γ : AdmissibleGamma F ν φ) :
      epsilon F (induced F F ν.character) ψ s = lineEpsilon F ν φ γ s := by
    subst φ
    rw [epsilon_induced F F ψ ν γ, langlandsConstant_one_extension F F
      (Module.finrank_self F) ψ, Units.val_one, one_mul]
  exact he ψ ht Γ

theorem lineEpsilon_one_extension (ψ : LocalAddCharData F)
    (ν : LocalQuasiCharData F) (ν' : LocalQuasiCharData T)
    (he : ∀ x : Tˣ, ν'.character x = ν.character (normUnits F T x))
    (Γ : AdmissibleGamma F ν ψ) (Γ' : AdmissibleGamma T ν' (traceAddCharData F T ψ))
    (s : ℂ) :
    lineEpsilon T ν' (traceAddCharData F T ψ) Γ' s = lineEpsilon F ν ψ Γ s := by
  have hc : Fourier.pullLine F T ν'.character = ν.character := by
    apply ContinuousMonoidHom.ext
    intro x
    rw [Fourier.pullLine_apply, he]
    apply congrArg ν.character
    apply Units.ext
    rw [coe_normUnits]
    exact (Algebra.norm_algebraMap (R := F) (S := T) (x:F)).trans (by rw [h,pow_one])
  obtain ⟨i⟩ := Fourier.degree_one_induction F T h ν'.character
  rw [hc] at i
  obtain ⟨j⟩ := Fourier.degree_one_induction F F (Module.finrank_self F) ν.character
  have hv := epsilon_iso F _ _ (smooth_induced F T ν'.character)
    (smooth_induced F F ν.character) (i ≪≫ j.symm) ψ s
  rwa [epsilon_induced F T ψ ν' Γ', langlandsConstant_one_extension F T h ψ, Units.val_one,
    one_mul, induced_self_epsilon F ψ ν Γ] at hv

end GL3LLC.LocalWeil
