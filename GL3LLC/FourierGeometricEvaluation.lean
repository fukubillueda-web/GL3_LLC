import GL3LLC.FourierGeometricRoots
import GL3LLC.FourierQuarticBranch

/-!
# Evaluating the completed chart at geometric integral points

Adjoin the point to the embedded coefficient field. This finite
extension is complete, so evaluation factors through its chart and
sends the defining ideal into the geometric open unit disk.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Fourier.Component

open Quartic

noncomputable section

variable (F T : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field T] [ValuativeRel T] [TopologicalSpace T]
    [IsNonarchimedeanLocalField T] [Algebra F T] [ValuativeExtension F T] [Module.Finite F T]

private theorem mem_integers_of_integral (K : Type) [Field K] [Algebra F K] [Module.Finite F K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeExtension F K] (j : K →ₐ[F] AlgebraicClosure F) (x : K)
    (hx : IsIntegral (ringOfIntegers F) (j x)) : x ∈ ringOfIntegers K := by
  have hi := (isIntegral_algHom_iff (j.restrictScalars (ringOfIntegers F))
    j.injective (x := x)).mp hx
  letI := ringOfIntegers_isIntegralClosure F K
  obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := ringOfIntegers K)).mp hi
  rw [← hy]
  exact y.property

variable [CharP F 3]

/-- A geometric point with integral coordinate defines a homomorphism
on the whole completed chart, preserving strict positivity. -/
theorem chart_evaluation (i : T →ₐ[F] AlgebraicClosure F) (z : AlgebraicClosure F)
    (hz : IsIntegral (ringOfIntegers F) z) :
    ∃ e : Chart T →+* AlgebraicClosure F,
      (∀ b : ringOfIntegers T, e (chartC T b) = i b) ∧
      e (chartX T) = z ∧ ∀ r ∈ small T, Positive F (e r) := by
  let E := IntermediateField.adjoin F ({z} : Set (AlgebraicClosure F))
  letI : Module.Finite F E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  letI : Module.Finite F i.fieldRange := Module.Finite.equiv
    (AlgEquiv.ofInjectiveField i).toLinearEquiv
  let K := i.fieldRange ⊔ E
  letI : Module.Finite F K := IntermediateField.finiteDimensional_sup i.fieldRange E
  let j : T →ₐ[F] K := i.codRestrict K.toSubalgebra
    (fun x => (show i.fieldRange ≤ K from le_sup_left) ⟨x, rfl⟩)
  letI : Algebra T K := j.toAlgebra
  letI : IsScalarTower F T K := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  obtain ⟨v, τ, hK, hv⟩ := BoundaryCompositum.exists_local_structure F K
  letI : ValuativeExtension T K := BoundaryCompositum.valuative_of_tower F T K
  letI : CharP K 3 :=
    (RingHom.charP_iff (algebraMap F K) (algebraMap F K).injective 3).mp inferInstance
  let u : K := ⟨z, (show E ≤ K from le_sup_right)
    (IntermediateField.mem_adjoin_simple_self F z)⟩
  let a : ringOfIntegers K := ⟨u, mem_integers_of_integral F K K.val u hz⟩
  obtain ⟨f, hf, hC, hX, _⟩ := chart_extension T K
  refine ⟨K.val.toRingHom.comp ((chartEval K a).comp f), ?_, ?_, ?_⟩
  · intro b
    rw [RingHom.comp_apply, RingHom.comp_apply, hC, eval_C_chart]
    rfl
  · rw [RingHom.comp_apply, RingHom.comp_apply, hX, eval_X_chart]
    rfl
  · intro r hr
    exact (positive_iff F K K.val _).mpr (eval_small K a (hf r hr))

end

end GL3LLC.Fourier.Component
