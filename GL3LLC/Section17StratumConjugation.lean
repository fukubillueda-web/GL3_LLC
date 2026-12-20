import GL3LLC.Section17IwahoriPowers
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Algebra.Equiv

open LanglandsFirstMainLemma

namespace GL3LLC.Section17StratumConjugation

open GL3LLC.Section17IwahoriPowers
open GL3LLC.Section17IwahoriTrace

/-! Standardizing an occurring simple character inside the same actual
representation. The change is made to the parameter embedding and vector,
using a single synchronized conjugating element. -/

section Algebra

variable (F : Type*) [Field F]

/-- Algebra conjugation in the direction which standardizes the lattice
chain: `B ↦ h⁻¹ * B * h`. -/
noncomputable def conjugateMatrixAlgEquiv
    (h : Matrix.GeneralLinearGroup (Fin 3) F) :
    Matrix (Fin 3) (Fin 3) F ≃ₐ[F] Matrix (Fin 3) (Fin 3) F :=
  MulSemiringAction.toAlgEquiv F (Matrix (Fin 3) (Fin 3) F)
    (ConjAct.toConjAct h⁻¹)

@[simp] theorem conjugateMatrixAlgEquiv_apply
    (h : Matrix.GeneralLinearGroup (Fin 3) F)
    (B : Matrix (Fin 3) (Fin 3) F) :
    conjugateMatrixAlgEquiv F h B =
      ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * B *
        (h : Matrix (Fin 3) (Fin 3) F) := by
  simp [conjugateMatrixAlgEquiv, ConjAct.units_smul_def]

/-- The same field embedded after the chosen lattice-chain conjugation. -/
noncomputable def conjugatedEmbedding
    {E : Type*} [Field E] [Algebra F E]
    (h : Matrix.GeneralLinearGroup (Fin 3) F)
    (emb : E →ₐ[F] Matrix (Fin 3) (Fin 3) F) :
    E →ₐ[F] Matrix (Fin 3) (Fin 3) F :=
  (conjugateMatrixAlgEquiv F h).toAlgHom.comp emb

@[simp] theorem conjugatedEmbedding_apply
    {E : Type*} [Field E] [Algebra F E]
    (h : Matrix.GeneralLinearGroup (Fin 3) F)
    (emb : E →ₐ[F] Matrix (Fin 3) (Fin 3) F) (x : E) :
    conjugatedEmbedding F h emb x =
      ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * emb x *
        (h : Matrix (Fin 3) (Fin 3) F) := by
  simp [conjugatedEmbedding]

/-- Conjugating the group variable transfers conjugation in the opposite
direction to the trace parameter. -/
theorem trace_parameter_conjugation
    (h g : Matrix.GeneralLinearGroup (Fin 3) F)
    (beta : Matrix (Fin 3) (Fin 3) F) :
    Matrix.trace (beta *
      (((h * g * h⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) :
        Matrix (Fin 3) (Fin 3) F) - 1)) =
      Matrix.trace
        ((((h⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * beta *
          (h : Matrix (Fin 3) (Fin 3) F)) *
            ((g : Matrix (Fin 3) (Fin 3) F) - 1)) := by
  have hdiff :
      (((h * g * h⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) :
        Matrix (Fin 3) (Fin 3) F) - 1) =
      (h : Matrix (Fin 3) (Fin 3) F) *
        ((g : Matrix (Fin 3) (Fin 3) F) - 1) *
          ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) := by
    simp [Units.val_mul, mul_sub, sub_mul, mul_assoc]
  rw [hdiff]
  rw [Matrix.trace_mul_cycle']
  congr 1
  noncomm_ring

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Intertwining on vectors uses the original representation throughout. -/
theorem representation_conjugation_intertwining
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (h g : Matrix.GeneralLinearGroup (Fin 3) F) (v : V) :
    rho g (rho h⁻¹ v) = rho h⁻¹ (rho (h * g * h⁻¹) v) := by
  simp [← Module.End.mul_apply, ← map_mul, mul_assoc]

theorem inverse_translate_ne_zero
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (h : Matrix.GeneralLinearGroup (Fin 3) F) (v : V) (hv : v ≠ 0) :
    rho h⁻¹ v ≠ 0 := by
  intro hz
  apply hv
  have hback := congrArg (fun z : V => rho h z) hz
  simpa using hback

end Algebra

section LocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A raw radical-containment statement for the synchronized conjugation
is exactly radical containment for the conjugated algebra embedding. -/
theorem conjugatedEmbedding_radical
    {E : Type*} [Field E] [Algebra F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (h : Matrix.GeneralLinearGroup (Fin 3) F)
    (emb : E →ₐ[F] Matrix (Fin 3) (Fin 3) F)
    (hrad : ∀ x : E, x ∈ lattice E 1 →
      IsIwahoriRadical F (((h⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) :
        Matrix (Fin 3) (Fin 3) F) * emb x *
        (h : Matrix (Fin 3) (Fin 3) F))) :
    ∀ x : E, x ∈ lattice E 1 →
      IsIwahoriRadical F (conjugatedEmbedding F h emb x) := by
  intro x hx
  simpa only [conjugatedEmbedding_apply] using hrad x hx

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An occurring character on the conjugate of the standard deep Iwahori
group gives a nonzero eigenvector on the standard group, with parameter
`h⁻¹ * beta * h`, in the same representation `rho`. -/
theorem standardize_occurring_iwahori_eigenvector
    (N : ℤ) (psi : ContinuousAddChar F)
    (h : Matrix.GeneralLinearGroup (Fin 3) F)
    (beta : Matrix (Fin 3) (Fin 3) F)
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (v : V) (hv : v ≠ 0)
    (heigen : ∀ g : Matrix.GeneralLinearGroup (Fin 3) F,
      InIwahoriPower F N
        (((h⁻¹ * g * h : Matrix.GeneralLinearGroup (Fin 3) F) :
          Matrix (Fin 3) (Fin 3) F) - 1) →
      rho g v = (psi (Matrix.trace (beta * ((g : Matrix (Fin 3) (Fin 3) F) - 1))) : ℂ) • v) :
    rho h⁻¹ v ≠ 0 ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin 3) F,
        InIwahoriPower F N ((g : Matrix (Fin 3) (Fin 3) F) - 1) →
        rho g (rho h⁻¹ v) =
          (psi (Matrix.trace
            ((((h⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * beta *
              (h : Matrix (Fin 3) (Fin 3) F)) *
              ((g : Matrix (Fin 3) (Fin 3) F) - 1))) : ℂ) • rho h⁻¹ v := by
  refine ⟨inverse_translate_ne_zero F rho h v hv, ?_⟩
  intro g hg
  have hgconj : InIwahoriPower F N
      (((h⁻¹ * (h * g * h⁻¹) * h : Matrix.GeneralLinearGroup (Fin 3) F) :
        Matrix (Fin 3) (Fin 3) F) - 1) := by
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hg
  have he := heigen (h * g * h⁻¹) hgconj
  rw [trace_parameter_conjugation F h g beta] at he
  rw [representation_conjugation_intertwining F rho h g v, he, map_smul]

end LocalField

end GL3LLC.Section17StratumConjugation
