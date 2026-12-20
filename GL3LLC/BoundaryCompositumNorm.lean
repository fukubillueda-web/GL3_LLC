import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Norm.Transitivity

/-! # Compositum identities for the boundary norm pullback

For extensions of coprime degrees, multiplication identifies the tensor product
with the given compositum. This transports the norm and trace by scalar extension.
-/

namespace GL3LLC.BoundaryCompositum

open scoped Classical TensorProduct

variable (F E T K : Type) [Field F] [Field E] [Field T] [Field K]
  [Algebra F E] [Algebra F T] [Algebra F K] [Algebra E K] [Algebra T K]
  [IsScalarTower F E K] [IsScalarTower F T K]
  (hcop : (Module.finrank F E).Coprime (Module.finrank F T))
  (hdeg : Module.finrank F E = 3) (ht : ¬ 3 ∣ Module.finrank F T)
  (hK : Module.finrank E K = Module.finrank F T)

section BaseChange

variable [Module.Finite F T] [Module.Finite E K]

include hcop hK in
/-- On a compositum of full degree the multiplication map is the scalar
extension isomorphism, with a prescribed value on every pure tensor. -/
theorem exists_tensor_equiv :
    ∃ e : (E ⊗[F] T) ≃ₐ[E] K, ∀ (a : E) (x : T),
      e (a ⊗ₜ[F] x) = algebraMap E K a * algebraMap T K x := by
  have hf : IsField (E ⊗[F] T) := by
    apply IntermediateField.LinearDisjoint.isField_of_forall F E T
    intro L _ _ i j
    apply IntermediateField.LinearDisjoint.of_finrank_coprime
    have hi : Module.finrank F E = Module.finrank F i.fieldRange :=
      (AlgEquiv.ofInjectiveField i).toLinearEquiv.finrank_eq
    have hj : Module.finrank F T = Module.finrank F j.fieldRange :=
      (AlgEquiv.ofInjectiveField j).toLinearEquiv.finrank_eq
    rwa [← hi, ← hj]
  letI := hf.toField
  let f : (E ⊗[F] T) →ₐ[E] K := Algebra.TensorProduct.lift (Algebra.ofId E K)
    (IsScalarTower.toAlgHom F T K) (fun _ _ => mul_comm _ _)
  have hdim : Module.finrank E (E ⊗[F] T) = Module.finrank E K := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hK]
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f.toLinearMap)).mp f.injective
  refine ⟨AlgEquiv.ofBijective f ⟨f.injective, hs⟩, fun a x => ?_⟩
  change f (a ⊗ₜ[F] x) = _
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

include hcop hK in
private theorem scalar_extension_lmul (x : T) :
    ∃ e : (E ⊗[F] T) ≃ₗ[E] K, Algebra.lmul E K (algebraMap T K x) =
      e.conj ((Algebra.lmul F T x).baseChange E) := by
  obtain ⟨e, he⟩ := exists_tensor_equiv F E T K hcop hK
  refine ⟨e.toLinearEquiv, ?_⟩
  rw [Algebra.baseChange_lmul]
  ext y
  change algebraMap T K x * y = e ((1 ⊗ₜ[F] x) * e.symm y)
  rw [map_mul, he, map_one, one_mul, e.apply_symm_apply]

include hcop hK in
theorem norm_baseChange (x : T) :
    Algebra.norm E (algebraMap T K x) = algebraMap F E (Algebra.norm F x) := by
  obtain ⟨e, he⟩ := scalar_extension_lmul F E T K hcop hK x
  rw [Algebra.norm_apply, Algebra.norm_apply, he, LinearEquiv.conj_apply,
    LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_baseChange]

include hcop hK in
theorem trace_baseChange (x : T) :
    Algebra.trace E K (algebraMap T K x) = algebraMap F E (Algebra.trace F T x) := by
  obtain ⟨e, he⟩ := scalar_extension_lmul F E T K hcop hK x
  rw [Algebra.trace_apply, Algebra.trace_apply, he, LinearMap.trace_conj', LinearMap.trace_baseChange]

end BaseChange

omit [Algebra T K] [IsScalarTower F T K] in
include hK in
theorem norm_scalar_mul (a : F) (β : E) :
    Algebra.norm E (algebraMap F K a * algebraMap E K β) =
      (algebraMap F E a * β) ^ Module.finrank F T := by
  rw [IsScalarTower.algebraMap_apply F E K, ← map_mul, Algebra.norm_algebraMap, hK]

theorem norm_commute (z : K) :
    Algebra.norm F (Algebra.norm E z) = Algebra.norm F (Algebra.norm T z) := by
  rw [Algebra.norm_norm, Algebra.norm_norm]

variable [Module.Finite F T]

include hK in
theorem swapped_degree : Module.finrank T K = Module.finrank F E := by
  apply Nat.mul_left_cancel (show 0 < Module.finrank F T from Module.finrank_pos)
  rw [Module.finrank_mul_finrank, ← Module.finrank_mul_finrank F E K, hK, mul_comm]

variable [Module.Finite F E] [Module.Finite E K] [Module.Finite T K]

theorem trace_commute (z : K) :
    Algebra.trace F E (Algebra.trace E K z) = Algebra.trace F T (Algebra.trace T K z) := by
  rw [Algebra.trace_trace, Algebra.trace_trace]

theorem trace_comp :
    Algebra.trace F E ∘ Algebra.trace E K = Algebra.trace F T ∘ Algebra.trace T K :=
  funext (trace_commute F E T K)

/-- The trace expression used after rescaling the additive character and
the cubic parameter by reciprocal factors. -/
theorem trace_rescaled (a : F) (ha : a ≠ 0) (β : E) (x : K) :
    Algebra.trace F T ((algebraMap F T a)⁻¹ * Algebra.trace T K
        ((algebraMap F K a * algebraMap E K β) * x)) =
      Algebra.trace F E (β * Algebra.trace E K x) := by
  have haT : algebraMap F T a ≠ 0 := (map_ne_zero (algebraMap F T)).mpr ha
  rw [IsScalarTower.algebraMap_apply F T K, mul_assoc, ← Algebra.smul_def,
    map_smul, smul_eq_mul, inv_mul_cancel_left₀ haT, ← trace_commute F E T K,
    ← Algebra.smul_def, map_smul, smul_eq_mul]

include hdeg ht hK

omit [Module.Finite F E] [Module.Finite T K] in
theorem norm_from_T (x : T) :
    Algebra.norm E (algebraMap T K x) = algebraMap F E (Algebra.norm F x) :=
  norm_baseChange F E T K (by rw [hdeg]; exact Nat.prime_three.coprime_iff_not_dvd.mpr ht) hK x

omit [Module.Finite F E] [Module.Finite T K] in
theorem trace_from_T (x : T) :
    Algebra.trace E K (algebraMap T K x) = algebraMap F E (Algebra.trace F T x) :=
  trace_baseChange F E T K (by rw [hdeg]; exact Nat.prime_three.coprime_iff_not_dvd.mpr ht) hK x

omit [Module.Finite E K] in
theorem norm_from_E (y : E) :
    Algebra.norm T (algebraMap E K y) = algebraMap F T (Algebra.norm F y) :=
  norm_baseChange F T E K (by
    rw [hdeg, Nat.coprime_comm]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr ht) (swapped_degree F E T K hK) y

omit [Module.Finite E K] in
theorem trace_from_E (y : E) :
    Algebra.trace T K (algebraMap E K y) = algebraMap F T (Algebra.trace F E y) :=
  trace_baseChange F T E K (by
    rw [hdeg, Nat.coprime_comm]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr ht) (swapped_degree F E T K hK) y

end GL3LLC.BoundaryCompositum
