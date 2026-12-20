import GL3LLC.AllAutomorphicClasses
import GL3LLC.VectorIntertwining

/-!
# Determinant characters as smooth irreducible representations of GL₃

Twisting the trivial representation on the complex line realizes the
one-dimensional examples with zero monodromy.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.Full

open GodementJacquet Section17Supercuspidal

noncomputable section

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

private def trivialLine (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Irr F where
  space := ℂ
  rep := Representation.trivial ℂ (Group3 F) ℂ
  smooth := fun _ => ⟨1, by decide, fun _ _ => rfl⟩
  irr := (VectorInduction.irreducible_criterion _).mpr
    ⟨inferInstance, fun A _ hA => (eq_bot_or_eq_top A).resolve_left hA⟩

/-- The character χ composed with determinant, on the complex line. -/
def detLine (χ : ContinuousQuasiChar F) : Irr F := (trivialLine F).twist χ

variable (χ : ContinuousQuasiChar F)

@[simp] theorem detLine_apply (g : Group3 F) (v : ℂ) :
    (detLine χ).rep g v = (χ (Matrix.GeneralLinearGroup.det g) : ℂ) * v :=
  twist_apply F (Representation.trivial ℂ (Group3 F) ℂ) χ g v

@[simp] theorem detLine_dim : Module.finrank ℂ (detLine χ).space = 1 :=
  Module.finrank_self ℂ

theorem detLine_smooth : IsSmooth (detLine χ).rep := (detLine χ).smooth

theorem detLine_irreducible : (detLine χ).rep.IsIrreducible := (detLine χ).irr

theorem detLine_admissible : (detLine χ).cls.Admissible := by
  rw [Irr.admissible_cls]
  letI : FiniteDimensional ℂ (detLine χ).space := inferInstanceAs (FiniteDimensional ℂ ℂ)
  intro d hd
  infer_instance

theorem detLine_scalar : (detLine χ).cls.Scalar (χ^3) := by
  have h : (trivialLine F).cls.Scalar 1 := by
    rw [Irr.scalar_cls]
    intro t v
    change v = ((1 : ℂˣ) : ℂ) • v
    rw [Units.val_one, one_smul]
  have hs := IrrClass.scalar_twist h χ
  rw [show (1 : ContinuousQuasiChar F) * χ^3 = χ^3 by ext; simp] at hs
  exact hs

theorem detLine_twist_mul (ν : ContinuousQuasiChar F) :
    (detLine χ).cls.twist ν = (detLine (χ * ν)).cls :=
  IrrClass.twist_twist (trivialLine F).cls χ ν

theorem detLine_twist :
    (detLine (1 : ContinuousQuasiChar F)).cls.twist χ = (detLine χ).cls := by
  rw [detLine_twist_mul, show (1 : ContinuousQuasiChar F) * χ = χ by ext; simp]

end

end GL3LLC.Full
