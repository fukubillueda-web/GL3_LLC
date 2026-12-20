import GL3LLC.Section17LoweringDeterminantCharacter
import GL3LLC.Section17IwahoriTrace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic

/-!
# A fixed vector in an actual inverse determinant twist

The group, representation and twist in this file are Mathlib's actual
general linear group and representations by complex-linear endomorphisms.
The only representation-theoretic input is the displayed eigenvector
identity. The character and its determinant values come from the proved
local-field calculation. No conductor bound for representations is claimed.
-/

open LanglandsFirstMainLemma
open GL3LLC.Section17DeterminantDepth
open GL3LLC.Section17IwahoriTrace
open GL3LLC.Section17LoweringDeterminantCharacter

namespace GL3LLC.Section17IwahoriFixedVector

noncomputable section

section Twist

variable {F V : Type*} [Field F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V]

/-- The actual representation `rho ⊗ (chi⁻¹ ∘ det)` on the same space. -/
def inverseDeterminantTwist
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi : ContinuousQuasiChar F) :
    Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V where
  toFun g := (chi (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ • rho g
  map_one' := by simp
  map_mul' g h := by
    ext v
    simp [map_mul, Module.End.mul_apply, smul_smul, mul_comm]

@[simp]
theorem inverseDeterminantTwist_apply
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi : ContinuousQuasiChar F)
    (g : Matrix.GeneralLinearGroup (Fin 3) F) (v : V) :
    inverseDeterminantTwist rho chi g v =
      (chi (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ • rho g v := rfl

end Twist

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Positive entry depth makes `1+X` an actual element of `GL₃(F)`. -/
def oneAddGL {a : ℕ} (ha : 0 < a)
    (X : Matrix (Fin 3) (Fin 3) F) (hX : HasEntryDepth F (a : ℤ) X) :
    Matrix.GeneralLinearGroup (Fin 3) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + X) (det_one_add_ne_zero F ha hX)

@[simp]
theorem coe_oneAddGL {a : ℕ} (ha : 0 < a)
    (X : Matrix (Fin 3) (Fin 3) F) (hX : HasEntryDepth F (a : ℤ) X) :
    (oneAddGL F ha X hX : Matrix (Fin 3) (Fin 3) F) = 1 + X := by
  simp [oneAddGL]

@[simp]
theorem det_oneAddGL {a : ℕ} (ha : 0 < a)
    (X : Matrix (Fin 3) (Fin 3) F) (hX : HasEntryDepth F (a : ℤ) X) :
    Matrix.GeneralLinearGroup.det (oneAddGL F ha X hX) =
      detOneAddUnit F ha X hX := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.det]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- A genuine determinant twist cancels a prescribed eigenvalue when the
character's value on the determinant equals that eigenvalue. -/
theorem inverse_twist_fixes_eigenvector
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (chi : ContinuousQuasiChar F)
    (g : Matrix.GeneralLinearGroup (Fin 3) F) (z : ℂˣ) (v : V)
    (hchi : chi (Matrix.GeneralLinearGroup.det g) = z)
    (hv : rho g v = (z : ℂ) • v) :
    inverseDeterminantTwist rho chi g v = v := by
  rw [inverseDeterminantTwist_apply, hchi, hv, smul_smul,
    inv_mul_cancel₀ (Units.ne_zero z), one_smul]

/-- The actual group element `1 + pi^a • Y` for an integral Iwahori matrix. -/
def iwahoriElement {a : ℕ} (ha : 0 < a)
    (pi : F) (hpi : ord F pi = 1)
    (Y : Matrix (Fin 3) (Fin 3) F) (hY : IsIntegralIwahori F Y) :
    Matrix.GeneralLinearGroup (Fin 3) F :=
  oneAddGL F ha (pi ^ a • Y)
    (Section17IwahoriTrace.uniformizer_pow_smul_hasEntryDepth F a pi hpi hY)

/-- The character constructed from the local-field data produces a nonzero
fixed vector in the actual inverse determinant-character twist of `rho`.
The sole representation-theoretic hypothesis is the occurring eigenvector
equation on the actual scaled Iwahori matrices. -/
theorem exists_inverse_twist_fixed_vector
    (a : ℕ) (ha : 0 < a)
    (psi : ContinuousAddChar F) (hpsi : IsAdditiveConductor F psi (-1))
    (b : F) (hb : ord F b = ((-(a : ℤ)) : WithTop ℤ))
    (pi : F) (hpi : ord F pi = 1)
    (beta : Matrix (Fin 3) (Fin 3) F)
    (hbeta : IsIwahoriRadical F (pi ^ a • (beta - b • 1)))
    (rho : Representation ℂ (Matrix.GeneralLinearGroup (Fin 3) F) V)
    (v : V) (hv : v ≠ 0)
    (heigen : ∀ (Y : Matrix (Fin 3) (Fin 3) F) (hY : IsIntegralIwahori F Y),
      rho (iwahoriElement F ha pi hpi Y hY) v =
        (psi (Matrix.trace (beta * (pi ^ a • Y))) : ℂ) • v) :
    ∃ chi : ContinuousQuasiChar F,
      IsMultiplicativeConductor F chi (a + 1) ∧
      ∃ w : V, w ≠ 0 ∧
        ∀ (Y : Matrix (Fin 3) (Fin 3) F) (hY : IsIntegralIwahori F Y),
          inverseDeterminantTwist rho chi (iwahoriElement F ha pi hpi Y hY) w = w := by
  obtain ⟨chi, hcond, hchi⟩ := exists_lowering_character_for_iwahori
    F a ha psi hpsi b hb pi hpi beta hbeta
  refine ⟨chi, hcond, v, hv, ?_⟩
  intro Y hY
  apply inverse_twist_fixes_eigenvector F rho chi
    (iwahoriElement F ha pi hpi Y hY)
    (psi (Matrix.trace (beta * (pi ^ a • Y)))) v
  · simpa only [iwahoriElement, det_oneAddGL] using hchi Y hY
  · exact heigen Y hY

end

end GL3LLC.Section17IwahoriFixedVector

#print axioms GL3LLC.Section17IwahoriFixedVector.inverseDeterminantTwist
#print axioms GL3LLC.Section17IwahoriFixedVector.det_oneAddGL
#print axioms GL3LLC.Section17IwahoriFixedVector.exists_inverse_twist_fixed_vector
