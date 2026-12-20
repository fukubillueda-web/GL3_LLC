import GL3LLC.MonomialInduction

/-!
# Twisting induced characters

In the point basis, twisting the ambient representation by a character
amounts to multiplying the stabilizer character by its restriction.
The diagonal change of basis uses the inverses of the values on the section.
-/

namespace GL3LLC.MonomialInduction

open CategoryTheory CubicInductionConstant

noncomputable section

variable {G : Type} [Group G]

/-- Twisting by a character leaves the underlying vector space unchanged. -/
def twist (V : FDRep ℂ G) (ν : G →* ℂˣ) : FDRep ℂ G :=
  FDRep.of (V := V)
    { toFun := fun g => (ν g : ℂ) • V.ρ g
      map_one' := by simp
      map_mul' := by
        intro g k
        ext v
        simp [mul_smul]
        exact smul_comm _ _ _ }

variable (V : FDRep ℂ G) (μ ν : G →* ℂˣ)

@[simp]
theorem twist_apply (g : G) (v : V) :
    (twist V ν).ρ g v = (ν g : ℂ) • V.ρ g v := rfl

@[simp]
theorem finrank_twist : Module.finrank ℂ (twist V ν) = Module.finrank ℂ V := rfl

@[simp]
theorem twist_one : twist V 1 = V := by
  unfold twist
  change _ = FDRep.of (V := V) V.ρ
  apply congrArg (FDRep.of (V := V) (R := ℂ) (G := G))
  ext g v
  simp

@[simp]
theorem twist_twist : twist (twist V μ) ν = twist V (μ * ν) := by
  unfold twist
  apply congrArg (FDRep.of (V := V) (R := ℂ) (G := G))
  ext g v
  simp [mul_smul]
  exact smul_comm _ _ _

theorem determinantCharacter_twist :
    determinantCharacter (twist V ν) = determinantCharacter V * ν ^ Module.finrank ℂ V := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  rw [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, mul_comm]
  exact LinearMap.det_smul (ν g : ℂ) (V.ρ g)

namespace Frame

variable {H X : Type} [Group H] [Fintype X] [MulAction G X]

/-- Compatibility of twisting with induction, realized on the coset basis. -/
theorem twist_rep_iso (D : Frame G H X) (χ : H →* ℂˣ) (ν : G →* ℂˣ) :
    Nonempty (twist (D.rep χ) ν ≅ D.rep (χ * ν.comp D.i)) := by
  let χ' := χ * ν.comp D.i
  let e := (D.basis χ).equiv
    ((D.basis χ').unitsSMul fun y => (ν (D.s y))⁻¹) (Equiv.refl X)
  have he (y : X) :
      e (D.basis χ y) = ((ν (D.s y))⁻¹ : ℂˣ) • D.basis χ' y := by
    simp [e, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
  refine ⟨Action.mkIso e.toFGModuleCatIso (fun g => ?_)⟩
  ext : 1
  change e.toLinearMap.comp ((ν g : ℂ) • (D.rep χ).ρ g) =
    ((D.rep χ').ρ g).comp e.toLinearMap
  apply (D.basis χ).ext
  intro y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    D.rep_basis, map_smul, he, Units.smul_def, ← mul_smul]
  congr 1
  simp only [χ', MonoidHom.mul_apply, MonoidHom.comp_apply, D.i_cocycle, map_mul, map_inv,
    ← Units.val_mul]
  apply congrArg Units.val
  rw [eq_inv_mul_iff_mul_eq]
  ac_rfl

end Frame

end

end GL3LLC.MonomialInduction
