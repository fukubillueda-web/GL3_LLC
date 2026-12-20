import GL3LLC.VectorIntertwining
import GL3LLC.ClassicalGodementJacquet

/-!
# Determinant twists of vector-valued compact induction

Scaling a function at each argument by the character of its determinant
preserves its support. This realizes the equivalence between twisting
the induced representation and inducing the twisted subgroup action.
-/

open LanglandsFirstMainLemma

namespace GL3LLC.VectorInduction

open GodementJacquet Matrix.GeneralLinearGroup

noncomputable section

variable {F V W : Type} [Field F] [TopologicalSpace F] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (J : Subgroup (Group3 F)) (Λ : Representation ℂ J V) (ν : ContinuousQuasiChar F)

/-- The determinant twist restricted to the inducing subgroup. -/
def twistType : Representation ℂ J V where
  toFun j := (ν (det j.val) : ℂ) • Λ j
  map_one' := by simp
  map_mul' j k := by
    apply LinearMap.ext
    intro v
    simp [map_mul, Module.End.mul_apply, smul_smul, mul_comm]

@[simp] theorem twistType_apply (j : J) (v : V) :
    twistType J Λ ν j v = (ν (det j.val) : ℂ) • Λ j v := rfl

theorem twistType_irreducible_iff : (twistType J Λ ν).IsIrreducible ↔ Λ.IsIrreducible := by
  rw [irreducible_criterion,irreducible_criterion]
  have hmem (A : Submodule ℂ V) (z : ℂˣ) (v : V) :
      (z:ℂ) • v ∈ A ↔ v ∈ A := A.smul_mem_iff z.ne_zero
  simp only [twistType_apply,hmem]

theorem twistType_irreducible (hΛ : Λ.IsIrreducible) : (twistType J Λ ν).IsIrreducible :=
  (twistType_irreducible_iff J Λ ν).mpr hΛ

omit [TopologicalSpace F] in
private theorem scaled_support {f : Group3 F → V} (hf : FiniteSupportMod J f)
    (c : Group3 F → ℂ) : FiniteSupportMod J (fun g => c g • f g) := by
  obtain ⟨S,hS⟩ := hf
  exact ⟨S,fun g hg => hS g (fun h => hg (by simp [h]))⟩

private def scaleEquiv : space J Λ ≃ₗ[ℂ] space J (twistType J Λ ν) where
  toFun f := by
    refine ⟨fun g => (ν (det g) : ℂ) • f.val g, ?_, scaled_support J f.property.2 _⟩
    intro j g
    simp only [map_mul,Units.val_mul,f.property.1,twistType_apply,map_smul,smul_smul,mul_comm]
  invFun f := by
    refine ⟨fun g => (ν (det g) : ℂ)⁻¹ • f.val g, ?_, scaled_support J f.property.2 _⟩
    intro j g
    simp only [map_mul,Units.val_mul,f.property.1,twistType_apply,map_smul,
      mul_inv_rev, mul_smul, inv_smul_smul₀ (Units.ne_zero _)]
  left_inv f := Subtype.ext (funext fun g => inv_smul_smul₀ (ν (det g)).ne_zero (f.val g))
  right_inv f := Subtype.ext (funext fun g => smul_inv_smul₀ (ν (det g)).ne_zero (f.val g))
  map_add' f h := Subtype.ext (funext fun g => smul_add (ν (det g) : ℂ) (f.val g) (h.val g))
  map_smul' c f := Subtype.ext (funext fun g => smul_comm (ν (det g) : ℂ) c (f.val g))

/-- The twist commutes with compact induction. -/
def twist_equiv : Representation.Equiv (twist F (rep J Λ) ν) (rep J (twistType J Λ ν)) := by
  refine Representation.Equiv.mk (scaleEquiv J Λ ν) (fun g => LinearMap.ext fun f => ?_)
  apply Subtype.ext
  funext t
  change (ν (det t) : ℂ) • (twist F (rep J Λ) ν g f).val t =
    (ν (det (t * g)) : ℂ) • f.val (t * g)
  rw [twist_apply,map_mul,map_mul,Units.val_mul,mul_smul]
  rfl

@[simp] theorem twist_equiv_apply (f : space J Λ) (g : Group3 F) :
    ((twist_equiv J Λ ν).toLinearEquiv f).val g = (ν (det g) : ℂ) • f.val g := rfl

theorem twist_induced (ρ : Representation ℂ (Group3 F) W) (h : IsInduced J Λ ρ) :
    IsInduced J (twistType J Λ ν) (twist F ρ ν) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.trans (twist_equiv J Λ ν).toLinearEquiv,fun g w => ?_⟩
  rw [LinearEquiv.trans_apply, twist_apply, map_smul, he, ← twist_apply]
  exact (twist_equiv J Λ ν).toIntertwiningMap.isIntertwining _ _ _ _

end

end GL3LLC.VectorInduction
