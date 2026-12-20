import GL3LLC.BoundaryCompositumNorm
import GL3LLC.ArtinTraceCharacter

/-!
# Galois transport on the boundary compositum

Using the full-degree tensor description, an automorphism of the tame
field acts on the second tensor factor while fixing the cubic field.
The norm pullback is invariant under every such lift. The trace pullback
and its normalization are invariant under the original automorphism.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.BoundaryCompositum

open ArtinTraceCharacter
open scoped TensorProduct

section Compositum

variable (F E T K : Type) [Field F] [Field E] [Field T] [Field K]
  [Algebra F E] [Algebra F T] [Algebra F K] [Algebra E K] [Algebra T K]
  [IsScalarTower F E K] [IsScalarTower F T K]
  [Module.Finite F T] [Module.Finite E K]

/-- Transport the identity on the first tensor factor and the given
automorphism on the second through the compositum isomorphism. -/
theorem exists_lift (hcop : (Module.finrank F E).Coprime (Module.finrank F T))
    (hK : Module.finrank E K = Module.finrank F T) (g : T ≃ₐ[F] T) :
    ∃ σ : K ≃ₐ[E] K, ∀ t : T, σ (algebraMap T K t) = algebraMap T K (g t) := by
  obtain ⟨e, he⟩ := exists_tensor_equiv F E T K hcop hK
  let f := Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) g
  refine ⟨(e.symm.trans f).trans e, fun t => ?_⟩
  have ht (x : T) : e (1 ⊗ₜ[F] x) = algebraMap T K x := by rw [he, map_one, one_mul]
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, ← ht t, e.symm_apply_apply]
  exact ht (g t)

theorem exists_lift_of_cubic (hdeg : Module.finrank F E = 3) (ht : ¬ 3 ∣ Module.finrank F T)
    (hK : Module.finrank E K = Module.finrank F T) (g : T ≃ₐ[F] T) :
    ∃ σ : K ≃ₐ[E] K, ∀ t : T, σ (algebraMap T K t) = algebraMap T K (g t) :=
  exists_lift F E T K (by rw [hdeg]; exact Nat.prime_three.coprime_iff_not_dvd.mpr ht) hK g

end Compositum

section Norm

variable (E K : Type) [Field E] [Field K] [Algebra E K]

theorem normUnits_invariant (σ : K ≃ₐ[E] K) (x : Kˣ) :
    normUnits E K (Units.map σ.toAlgHom.toMonoidHom x) = normUnits E K x :=
  Units.ext (Algebra.norm_eq_of_algEquiv σ (x:K))

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension E K] [Module.Finite E K]

theorem compNorm_invariant (ξ : ContinuousQuasiChar E) (σ : K ≃ₐ[E] K) (x : Kˣ) :
    ξ.compNorm (S := K) (Units.map σ.toAlgHom.toMonoidHom x) = ξ.compNorm (S := K) x :=
  congrArg ξ (normUnits_invariant E K σ x)

end Norm

section Trace

variable (F T : Type) [Field F] [Field T]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel T] [TopologicalSpace T] [IsNonarchimedeanLocalField T]
  [Algebra F T] [ValuativeExtension F T] [Module.Finite F T] [Algebra.IsSeparable F T]
  (ψ : LocalAddCharData F)

theorem trace_pullback_invariant (g : T ≃ₐ[F] T) (x : T) :
    (traceAddCharData F T ψ).character (g x) = (traceAddCharData F T ψ).character x :=
  congrArg ψ.character (Algebra.trace_eq_of_algEquiv g x)

theorem normalized_trace_invariant (φ : LocalAddCharData T)
    (hsc : ∀ x : T, φ.character x =
      (traceAddCharData F T ψ).character ((ramificationIndex F T : T)⁻¹ * x))
    (g : T ≃ₐ[F] T) (x : T) : φ.character (g x) = φ.character x := by
  have h := trace_pullback_invariant F T ψ g ((ramificationIndex F T : T)⁻¹ * x)
  rw [map_mul, map_inv₀, map_natCast] at h
  rw [hsc, hsc, h]

end Trace

end GL3LLC.BoundaryCompositum
